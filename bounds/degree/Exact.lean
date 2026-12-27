import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer arithmetic for the kernel. Only operations on natural number
literals are fast there, so an integer is a difference of two of them. -/

namespace Hexagon.Degree

structure Z where
  p : Nat
  n : Nat

namespace Z
def add (a b : Z) : Z := ⟨Nat.add a.p b.p, Nat.add a.n b.n⟩
def sub (a b : Z) : Z := ⟨Nat.add a.p b.n, Nat.add a.n b.p⟩
def mul (a b : Z) : Z :=
  ⟨Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n), Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p)⟩
def scale (k : Nat) (a : Z) : Z := ⟨Nat.mul k a.p, Nat.mul k a.n⟩
def nat (k : Nat) : Z := ⟨k, 0⟩
def diff (a b : Nat) : Z := ⟨a, b⟩
/-- Cancel the common part. This keeps the numbers short. -/
def norm (a : Z) : Z := ⟨Nat.sub a.p a.n, Nat.sub a.n a.p⟩
def positive (a : Z) : Bool := Nat.ble (Nat.succ a.n) a.p

noncomputable def val (a : Z) : ℝ := (a.p : ℝ) - a.n

@[simp] theorem val_add (a b : Z) : (a.add b).val = a.val + b.val := by
  simp only [add, val, Nat.add_eq, Nat.cast_add]; ring
@[simp] theorem val_sub (a b : Z) : (a.sub b).val = a.val - b.val := by
  simp only [sub, val, Nat.add_eq, Nat.cast_add]; ring
@[simp] theorem val_mul (a b : Z) : (a.mul b).val = a.val * b.val := by
  simp only [mul, val, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]; ring
@[simp] theorem val_scale (k : Nat) (a : Z) : (a.scale k).val = k * a.val := by
  simp only [scale, val, Nat.mul_eq, Nat.cast_mul]; ring
@[simp] theorem val_nat (k : Nat) : (nat k).val = k := by simp [nat, val]
@[simp] theorem val_diff (a b : Nat) : (diff a b).val = a - b := rfl
@[simp] theorem val_norm (a : Z) : a.norm.val = a.val := by
  simp only [norm, val, Nat.sub_eq]
  rcases le_total a.n a.p with h | h
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h]; simp
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h]; simp
theorem val_positive {a : Z} (h : a.positive = true) : 0 < a.val := by
  have : a.n < a.p := Nat.le_of_ble_eq_true h
  exact sub_pos.mpr (by exact_mod_cast this)
end Z

/-- One step of symmetric elimination: p f - b c. -/
def cross (p f b c : Z) : Z := ((p.mul f).sub (b.mul c)).norm

@[simp] theorem val_cross (p f b c : Z) :
    (cross p f b c).val = p.val * f.val - b.val * c.val := by simp [cross]

def pos2 (a b c : Z) : Bool := a.positive && (cross a c b b).positive
def pos3 (a b c d e f : Z) : Bool :=
  a.positive && pos2 (cross a d b b) (cross a e b c) (cross a f c c)
def pos4 (a b c d e f g h i j : Z) : Bool :=
  a.positive && pos3 (cross a e b b) (cross a f b c) (cross a g b d)
    (cross a h c c) (cross a i c d) (cross a j d d)
/-- The rows of the upper triangle of a symmetric matrix. -/
def pos5 (a b c d e f g h i j k l m n o : Z) : Bool :=
  a.positive && pos4 (cross a f b b) (cross a g b c) (cross a h b d) (cross a i b e)
    (cross a j c c) (cross a k c d) (cross a l c e) (cross a m d d) (cross a n d e) (cross a o e e)

private theorem lift {a s Q R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) (h : a * Q = s^2 + R) : 0 ≤ Q :=
  nonneg_of_mul_nonneg_right (h ▸ add_nonneg (sq_nonneg s) hR) ha

theorem pos2_sound {a b c : Z} (h : pos2 a b c = true) (u v : ℝ) :
    0 ≤ a.val*u^2 + 2*b.val*u*v + c.val*v^2 := by
  simp only [pos2, Bool.and_eq_true] at h
  refine lift (s:=a.val*u+b.val*v) (Z.val_positive h.1)
    (mul_nonneg (Z.val_positive h.2).le (sq_nonneg v)) ?_
  rw [val_cross]; ring

theorem pos3_sound {a b c d e f : Z} (h : pos3 a b c d e f = true) (u v w : ℝ) :
    0 ≤ a.val*u^2 + 2*b.val*u*v + 2*c.val*u*w + d.val*v^2 + 2*e.val*v*w + f.val*w^2 := by
  simp only [pos3, Bool.and_eq_true] at h
  refine lift (s:=a.val*u+b.val*v+c.val*w) (Z.val_positive h.1) (pos2_sound h.2 v w) ?_
  simp only [val_cross]; ring

theorem pos4_sound {a b c d e f g h i j : Z} (t : pos4 a b c d e f g h i j = true)
    (u v w x : ℝ) :
    0 ≤ a.val*u^2 + 2*b.val*u*v + 2*c.val*u*w + 2*d.val*u*x + e.val*v^2 + 2*f.val*v*w
      + 2*g.val*v*x + h.val*w^2 + 2*i.val*w*x + j.val*x^2 := by
  simp only [pos4, Bool.and_eq_true] at t
  refine lift (s:=a.val*u+b.val*v+c.val*w+d.val*x) (Z.val_positive t.1)
    (pos3_sound t.2 v w x) ?_
  simp only [val_cross]; ring

theorem pos5_sound {a b c d e f g h i j k l m n o : Z}
    (t : pos5 a b c d e f g h i j k l m n o = true) (u v w x y : ℝ) :
    0 ≤ a.val*u^2 + 2*b.val*u*v + 2*c.val*u*w + 2*d.val*u*x + 2*e.val*u*y + f.val*v^2
      + 2*g.val*v*w + 2*h.val*v*x + 2*i.val*v*y + j.val*w^2 + 2*k.val*w*x + 2*l.val*w*y
      + m.val*x^2 + 2*n.val*x*y + o.val*y^2 := by
  simp only [pos5, Bool.and_eq_true] at t
  refine lift (s:=a.val*u+b.val*v+c.val*w+d.val*x+e.val*y) (Z.val_positive t.1)
    (pos4_sound t.2 v w x y) ?_
  simp only [val_cross]; ring

#print axioms pos5_sound
end Hexagon.Degree
