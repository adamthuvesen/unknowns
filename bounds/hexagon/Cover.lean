import hexagon.Split
import hexagon.Leaf

namespace Hexagon.Grid
set_option maxHeartbeats 1500000
private noncomputable def halve (r : Bool) (x : ℝ) := if r then (1+x)/2 else x/2

private def Rel (r : Bool) (u v : Idx → ℝ) :=
  ∀ t, bez u t = 8 * bez v (halve r t)

private theorem localRel (r : Bool) (f : Cell → ℝ) (hf : f = valD ∨ f = valQ)
    (p : Idx → Cell) : Rel r (fun k => f (branch r k p)) (fun k => f (p k)) := by
  intro t
  rcases hf with rfl | rfl <;> cases r <;>
    simp only [bez, branch, valD, valQ, blend, halve, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Bool.false_eq_true, ↓reduceIte, cubic] <;> ring

private theorem swap (f : Idx → Idx → ℝ) (x y : ℝ) :
    bez (fun k => bez (fun h => f k h) y) x = bez (fun h => bez (fun k => f k h) x) y := by
  unfold bez cubic
  ring

private theorem liftEq {u v : Idx → ℝ} {x : ℝ} (h : ∀ k, u k = 8 * v k) :
    bez u x = 8 * bez v x := by
  unfold bez cubic
  simp only [h]
  ring

private theorem liftRel {r : Bool} {u v : Idx → Idx → ℝ} {x : ℝ}
    (h : ∀ j, Rel r (fun k => u k j) (fun k => v k j)) :
    Rel r (fun k => bez (fun j => u k j) x) (fun k => bez (fun j => v k j) x) := by
  intro t
  rw [swap u, swap v]
  exact liftEq fun j => h j t

def Holds (p : Grid) (w : Nat) : Prop :=
  ∀ x i o y j q : ℝ, x ∈ Set.Icc (0:ℝ) 1 → i ∈ Set.Icc (0:ℝ) 1 →
    o ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → j ∈ Set.Icc (0:ℝ) 1 →
    q ∈ Set.Icc (0:ℝ) 1 →
    (value p valQ x i o y j q - 2 * (w : ℝ)) ^ 3 ≤ value p valD x i o y j q * (w : ℝ)^2

private theorem cover {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ r t, t ∈ Set.Icc (0:ℝ) 1 ∧ x = halve r t := by
  rcases hx with ⟨hl,hu⟩
  by_cases h : x ≤ 1/2
  · exact ⟨false,2*x,⟨by linarith, by linarith⟩,by simp [halve]⟩
  · exact ⟨true,2*x-1,⟨by linarith, by linarith⟩, by simp only [halve, ↓reduceIte]; ring⟩

private theorem scale {m n s t : ℝ} {w : Nat}
    (h : (m - 2*((8*w : Nat) : ℝ))^3 ≤ n * ((8*w : Nat) : ℝ)^2)
    (hm : m = 8*s) (hn : n = 8*t) : (s - 2*(w:ℝ))^3 ≤ t * (w:ℝ)^2 := by
  rw [hm, hn, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h]

private theorem relAt {r : Bool} {u v : Idx → ℝ} {x : ℝ}
    (h : Rel r u v) : bez u x = 8 * bez v (halve r x) := h x

private theorem moveX (p : Grid) (r : Bool) (f : Cell → ℝ) (hf : f = valD ∨ f = valQ)
    (x i o y j q : ℝ) :
    value (cut r .x p) f x i o y j q = 8 * value p f (halve r x) i o y j q := by
  unfold value cut
  apply relAt
  apply liftRel; intro I
  apply liftRel; intro O
  apply liftRel; intro Y
  apply liftRel; intro J
  apply liftRel; intro Q
  apply localRel r f hf

private theorem moveI (p : Grid) (r : Bool) (f : Cell → ℝ) (hf : f = valD ∨ f = valQ)
    (x i o y j q : ℝ) :
    value (cut r .i p) f x i o y j q = 8 * value p f x (halve r i) o y j q := by
  unfold value cut
  apply liftEq; intro X
  apply relAt
  apply liftRel; intro O
  apply liftRel; intro Y
  apply liftRel; intro J
  apply liftRel; intro Q
  apply localRel r f hf

private theorem moveO (p : Grid) (r : Bool) (f : Cell → ℝ) (hf : f = valD ∨ f = valQ)
    (x i o y j q : ℝ) :
    value (cut r .o p) f x i o y j q = 8 * value p f x i (halve r o) y j q := by
  unfold value cut
  apply liftEq; intro X
  apply liftEq; intro I
  apply relAt
  apply liftRel; intro Y
  apply liftRel; intro J
  apply liftRel; intro Q
  apply localRel r f hf

private theorem moveY (p : Grid) (r : Bool) (f : Cell → ℝ) (hf : f = valD ∨ f = valQ)
    (x i o y j q : ℝ) :
    value (cut r .y p) f x i o y j q = 8 * value p f x i o (halve r y) j q := by
  unfold value cut
  apply liftEq; intro X
  apply liftEq; intro I
  apply liftEq; intro O
  apply relAt
  apply liftRel; intro J
  apply liftRel; intro Q
  apply localRel r f hf

private theorem moveJ (p : Grid) (r : Bool) (f : Cell → ℝ) (hf : f = valD ∨ f = valQ)
    (x i o y j q : ℝ) :
    value (cut r .j p) f x i o y j q = 8 * value p f x i o y (halve r j) q := by
  unfold value cut
  apply liftEq; intro X
  apply liftEq; intro I
  apply liftEq; intro O
  apply liftEq; intro Y
  apply relAt
  apply liftRel; intro Q
  apply localRel r f hf

private theorem moveQ (p : Grid) (r : Bool) (f : Cell → ℝ) (hf : f = valD ∨ f = valQ)
    (x i o y j q : ℝ) :
    value (cut r .q p) f x i o y j q = 8 * value p f x i o y j (halve r q) := by
  unfold value cut
  apply liftEq; intro X
  apply liftEq; intro I
  apply liftEq; intro O
  apply liftEq; intro Y
  apply liftEq; intro J
  apply relAt
  apply localRel r f hf

theorem join (p : Grid) (w : Nat) (axis : Axis)
    (h : ∀ r, Holds (cut r axis p) (8*w)) : Holds p w := by
  intro x i o y j q hx hi ho hy hj hq
  cases axis with
  | x =>
    obtain ⟨r,t,ht,rfl⟩ := cover hx
    have step := h r t i o y j q ht hi ho hy hj hq
    exact scale step (moveX p r valQ (.inr rfl) _ _ _ _ _ _)
      (moveX p r valD (.inl rfl) _ _ _ _ _ _)
  | i =>
    obtain ⟨r,t,ht,rfl⟩ := cover hi
    have step := h r x t o y j q hx ht ho hy hj hq
    exact scale step (moveI p r valQ (.inr rfl) _ _ _ _ _ _)
      (moveI p r valD (.inl rfl) _ _ _ _ _ _)
  | o =>
    obtain ⟨r,t,ht,rfl⟩ := cover ho
    have step := h r x i t y j q hx hi ht hy hj hq
    exact scale step (moveO p r valQ (.inr rfl) _ _ _ _ _ _)
      (moveO p r valD (.inl rfl) _ _ _ _ _ _)
  | y =>
    obtain ⟨r,t,ht,rfl⟩ := cover hy
    have step := h r x i o t j q hx hi ho ht hj hq
    exact scale step (moveY p r valQ (.inr rfl) _ _ _ _ _ _)
      (moveY p r valD (.inl rfl) _ _ _ _ _ _)
  | j =>
    obtain ⟨r,t,ht,rfl⟩ := cover hj
    have step := h r x i o y t q hx hi ho hy ht hq
    exact scale step (moveJ p r valQ (.inr rfl) _ _ _ _ _ _)
      (moveJ p r valD (.inl rfl) _ _ _ _ _ _)
  | q =>
    obtain ⟨r,t,ht,rfl⟩ := cover hq
    have step := h r x i o y j t hx hi ho hy hj ht
    exact scale step (moveQ p r valQ (.inr rfl) _ _ _ _ _ _)
      (moveQ p r valD (.inl rfl) _ _ _ _ _ _)

#print axioms join
end Hexagon.Grid
