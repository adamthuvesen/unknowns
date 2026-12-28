import quarter.Kernel
import Mathlib.Tactic.Tauto

namespace Petals.Quarter
open Finset

/-- Off a symbol x ≠ 0, a second symbol y agrees, differs, or is 0. Off 0 it is new or 0. -/
def color (c : Bool) (x y : Fin 5) : ℕ :=
  if x ≠ 0 ∧ y ≠ 0 ∧ (y ≠ x ↔ c = true) then 1 else 0

def fresh (x y : Fin 5) : ℕ := if x = 0 ∧ y ≠ 0 then 1 else 0

def zin (x y z : Fin 5) : ℤ :=
  if x ≠ 0 ∧ y ≠ 0 ∧ y ≠ x ∧ z ≠ 0 ∧ z ≠ x then (if y = z then 2 else -1) else 0

def zout (x y z : Fin 5) : ℤ :=
  if x = 0 ∧ y ≠ 0 ∧ z ≠ 0 then (if y = z then 3 else -1) else 0

/-- A sum over the lines depends only on the pattern counts. -/
theorem total {D : ℕ} {M : Type} [CommSemiring M] (F : Fin 5 → Fin 5 → Fin 5 → M)
    (inv : ∀ x y z, F x y z = ![F 0 0 0, F 1 0 0, F 0 1 0, F 0 0 1, F 1 1 0, F 1 2 0, F 1 0 1,
      F 1 0 2, F 0 1 1, F 0 1 2, F 1 1 1, F 1 1 2, F 1 2 1, F 1 2 2, F 1 2 3] (cls x y z))
    (f g h : Word D) {c : Fin 15 → ℕ} (hc : c = tally fun l => cls (f l) (g l) (h l)) :
    ∑ l, F (f l) (g l) (h l) = c 0 * F 0 0 0 + c 1 * F 1 0 0 + c 2 * F 0 1 0 + c 3 * F 0 0 1 +
      c 4 * F 1 1 0 + c 5 * F 1 2 0 + c 6 * F 1 0 1 + c 7 * F 1 0 2 + c 8 * F 0 1 1 +
      c 9 * F 0 1 2 + c 10 * F 1 1 1 + c 11 * F 1 1 2 + c 12 * F 1 2 1 + c 13 * F 1 2 2 +
      c 14 * F 1 2 3 := by
  rw [sum_congr rfl fun l _ => inv (f l) (g l) (h l),
    tally_sum (fun l => cls (f l) (g l) (h l)), ← hc]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

variable {D : ℕ}

def inner (f : Word D) : Finset (Fin D) := univ.filter (f · ≠ 0)
def outer (f : Word D) : Finset (Fin D) := univ.filter (f · = 0)

def colored (c : Bool) (f g : Word D) : ℕ := ∑ l, color c (f l) (g l)
def news (f g : Word D) : ℕ := ∑ l, fresh (f l) (g l)
def bothColored (c d : Bool) (f g h : Word D) : ℕ := ∑ l, color c (f l) (g l) * color d (f l) (h l)
def bothNew (f g h : Word D) : ℕ := ∑ l, fresh (f l) (g l) * fresh (f l) (h l)
def zins (f g h : Word D) : ℤ := ∑ l, zin (f l) (g l) (h l)
def zouts (f g h : Word D) : ℤ := ∑ l, zout (f l) (g l) (h l)

/-- The certificate row of g with respect to f. -/
def sig (T : Table) (f g : Word D) (i : ℕ) : List ℤ :=
  row T (inner f).card (colored false f g + colored true f g + news f g)
    (colored false f g + colored true f g) (colored false f g) i

/-- The kernel with every pattern count written as a sum over the lines. -/
theorem at3_eq (T : Table) (f g h : Word D) : at3 T f g h =
    let y (i j : ℕ) := dot (sig T f g i) (sig T f h j)
    let n : ℤ := (inner f).card
    let m : ℤ := (outer f).card
    let N (c d : Bool) : ℤ := bothColored c d f g h
    let e (c : Bool) : ℤ := bif c then 1 else 0
    let zi := zins f g h
    let zo := zouts f g h
    let lin (c d : Bool) : ℤ := n * N c d - colored c f g * colored d f h
    let lo : ℤ := m * bothNew f g h - news f g * news f h
    y 0 0 + pairing y 1 lin
      + pairing y 3 (fun c d => zi * ((n-1) * (N c d - e c * e d) -
          (colored c f g - e c) * (colored d f h - e d)))
      + pairing y 5 (fun c d => zo * lin c d)
      + y 7 7 * lo + y 8 8 * zi + y 9 9 * zo + y 10 10 * (zi * lo)
      + y 11 11 * (zo * ((m-1) * (bothNew f g h - 1) - (news f g - 1) * (news f h - 1)))
      + y 12 12 * (zi * zi - ∑ l, zin (f l) (g l) (h l) * zin (f l) (g l) (h l))
      + y 13 13 * (zi * zo)
      + y 14 14 * (zo * zo - ∑ l, zout (f l) (g l) (h l) * zout (f l) (g l) (h l)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = tally fun l => cls (f l) (g l) (h l) := ⟨_, rfl⟩
  have hn : (inner f).card = c 1 + c 4 + c 5 + c 6 + c 7 + c 10 + c 11 + c 12 + c 13 + c 14 := by
    rw [inner, card_filter, total (fun x _ _ => if x ≠ 0 then 1 else 0) (by decide) f g h hc]
    simp
  have hm : (outer f).card = c 0 + c 2 + c 3 + c 8 + c 9 := by
    rw [outer, card_filter, total (fun x _ _ => if x = 0 then 1 else 0) (by decide) f g h hc]
    simp
  have gs : colored false f g = c 4 + c 10 + c 11 := by
    rw [colored, total (fun x y _ => color false x y) (by decide) f g h hc]; simp [color]
  have go : colored true f g = c 5 + c 12 + c 13 + c 14 := by
    rw [colored, total (fun x y _ => color true x y) (by decide) f g h hc]; simp [color]
  have gn : news f g = c 2 + c 8 + c 9 := by
    rw [news, total (fun x y _ => fresh x y) (by decide) f g h hc]; simp [fresh]
  have hs : colored false f h = c 6 + c 10 + c 12 := by
    rw [colored, total (fun x _ y => color false x y) (by decide) f g h hc]; simp [color]
  have ho : colored true f h = c 7 + c 11 + c 13 + c 14 := by
    rw [colored, total (fun x _ y => color true x y) (by decide) f g h hc]; simp [color]
  have hn' : news f h = c 3 + c 8 + c 9 := by
    rw [news, total (fun x _ y => fresh x y) (by decide) f g h hc]; simp [fresh]
  have b0 : bothColored false false f g h = c 10 := by
    rw [bothColored, total (fun x y z => color false x y * color false x z) (by decide) f g h hc]
    simp [color]
  have b1 : bothColored false true f g h = c 11 := by
    rw [bothColored, total (fun x y z => color false x y * color true x z) (by decide) f g h hc]
    simp [color]
  have b2 : bothColored true false f g h = c 12 := by
    rw [bothColored, total (fun x y z => color true x y * color false x z) (by decide) f g h hc]
    simp [color]
  have b3 : bothColored true true f g h = c 13 + c 14 := by
    rw [bothColored, total (fun x y z => color true x y * color true x z) (by decide) f g h hc]
    simp [color]
  have bn : bothNew f g h = c 8 + c 9 := by
    rw [bothNew, total (fun x y z => fresh x y * fresh x z) (by decide) f g h hc]
    simp [fresh]
  have zi : zins f g h = 2 * c 13 - c 14 := by
    rw [zins, total zin (by decide) f g h hc]; simp [zin]; ring
  have zo : zouts f g h = 3 * c 8 - c 9 := by
    rw [zouts, total zout (by decide) f g h hc]; simp [zout]; ring
  have qi : ∑ l, zin (f l) (g l) (h l) * zin (f l) (g l) (h l) = 4 * c 13 + c 14 := by
    rw [total (fun x y z => zin x y z * zin x y z) (by decide) f g h hc]; simp [zin]; ring
  have qo : ∑ l, zout (f l) (g l) (h l) * zout (f l) (g l) (h l) = 9 * c 8 + c 9 := by
    rw [total (fun x y z => zout x y z * zout x y z) (by decide) f g h hc]; simp [zout]; ring
  simp only [at3, ← hc, kernel, force_eq, forceInt_eq, pairing, sig, entry, hn, hm, gs, go, gn, hs,
    ho, hn', b0, b1, b2, b3, bn, zi, zo, qi, qo, Bool.cond_true, Bool.cond_false]

namespace Gram
variable {β : Type}

theorem congr {K L : β → β → ℚ} (h : Gram K) (e : ∀ a b, L a b = K a b) : Gram L := by
  rwa [show L = K from funext fun a => funext fun b => e a b]

private theorem dot_eq (n : ℕ) : ∀ a b : List ℤ, a.length ≤ n →
    dot a b = ∑ r ∈ range n, a.getD r 0 * b.getD r 0 := by
  induction n with
  | zero => intro a b h; rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]; simp [dot]
  | succ n ih =>
    rintro (_ | ⟨a, as⟩) (_ | ⟨b, bs⟩) h
    · simp [dot]
    · simp [dot]
    · simp [dot]
    · rw [dot, ih as bs (by simpa using h), sum_range_succ']; simp [add_comm]

theorem dot [Fintype β] (R : β → List ℤ) : Gram fun a b => (Quarter.dot (R a) (R b) : ℚ) := by
  let n := univ.sup fun a => (R a).length
  have : Gram fun a b => ∑ r ∈ range n, ((R a).getD r 0 : ℚ) * (R b).getD r 0 := by
    refine Gram.sum _ fun r _ => ?_
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ a => (R a).getD r 0, fun _ => zero_le_one,
      fun a b => by simp⟩
  refine this.congr fun a b => ?_
  rw [dot_eq n _ _ (le_sup (f := fun a => (R a).length) (mem_univ a))]
  push_cast; rfl

/-- The centered kernel for features that live on the lines of J. -/
theorem cen (J : Finset (Fin D)) (U : Fin D → β → ℚ) (off : ∀ l ∉ J, ∀ p, U l p = 0) :
    Gram fun p q => J.card * ∑ l, U l p * U l q - (∑ l, U l p) * ∑ l, U l q := by
  refine (Gram.center J U).congr fun p q => ?_
  have (F : Fin D → ℚ) (h : ∀ l ∉ J, F l = 0) : ∑ l, F l = ∑ l ∈ J, F l :=
    (sum_subset (subset_univ J) fun l _ => h l).symm
  rw [this (fun l => U l p * U l q) fun l hl => by simp only [off l hl, zero_mul],
    this _ fun l hl => off l hl p, this _ fun l hl => off l hl q]

/-- A kernel on one line times the centered kernel on the other lines of J. -/
theorem cut (J : Finset (Fin D)) (U : Fin D → β → ℚ) (off : ∀ l ∉ J, ∀ p, U l p = 0)
    (z : Fin D → β → β → ℚ) (hz : ∀ l, Gram (z l)) (e : β → ℚ)
    (on : ∀ l p q, z l p q ≠ 0 → l ∈ J ∧ U l p = e p ∧ U l q = e q) :
    Gram fun p q => (∑ l, z l p q) * ((J.card - 1) * (∑ l, U l p * U l q - e p * e q) -
      (∑ l, U l p - e p) * (∑ l, U l q - e q)) := by
  have : Gram fun p q => ∑ l, z l p q * (((J.erase l).card : ℚ) *
      ∑ j, (if j = l then 0 else U j p) * (if j = l then 0 else U j q) -
      (∑ j, if j = l then 0 else U j p) * ∑ j, if j = l then 0 else U j q) :=
    Gram.sum _ fun l _ => (hz l).mul (cen (J.erase l) (fun j p => if j = l then 0 else U j p)
      fun j hj p => by
        by_cases h : j = l
        · simp [h]
        · simp [h, off j fun h' => hj (mem_erase.mpr ⟨h, h'⟩)])
  refine this.congr fun p q => ?_
  rw [sum_mul]
  refine sum_congr rfl fun l _ => ?_
  by_cases h0 : z l p q = 0
  · simp only [h0, zero_mul]
  obtain ⟨hl, ep, eq⟩ := on l p q h0
  have rest (F : Fin D → ℚ) : ∑ j, (if j = l then 0 else F j) = ∑ j, F j - F l := by
    rw [← add_sum_erase univ F (mem_univ l), ← add_sum_erase univ _ (mem_univ l)]
    simp only [ite_true, zero_add, add_sub_cancel_left]
    exact sum_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]
  have two (j : Fin D) : (if j = l then 0 else U j p) * (if j = l then 0 else U j q) =
      if j = l then 0 else U j p * U j q := by split_ifs <;> simp
  have c : ((J.erase l).card : ℚ) = J.card - 1 := by
    rw [card_erase_of_mem hl, Nat.cast_sub (card_pos.mpr ⟨l, hl⟩)]; simp
  simp only [two, rest, c, ep, eq]

/-- The square of a sum of line kernels without the diagonal. -/
theorem offdiag (z : Fin D → β → β → ℚ) (hz : ∀ l, Gram (z l)) :
    Gram fun p q => (∑ l, z l p q) * (∑ l, z l p q) - ∑ l, z l p q * z l p q := by
  have : Gram fun p q => ∑ l, ∑ j ∈ univ.erase l, z l p q * z j p q :=
    Gram.sum _ fun l _ => Gram.sum _ fun j _ => (hz l).mul (hz j)
  refine this.congr fun p q => ?_
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_sum, ← add_sum_erase univ _ (mem_univ l)]; ring

theorem zin (x : Fin 5) : Gram fun y z => (Quarter.zin x y z : ℚ) := by
  by_cases h : x = 0
  · exact Gram.zero.congr fun y z => by simp [Quarter.zin, h]
  · refine (Gram.center (univ.filter fun s : Fin 5 => s ≠ 0 ∧ s ≠ x)
      fun s y => if y = s then 1 else 0).congr ?_
    revert x; decide +kernel

theorem zout (x : Fin 5) : Gram fun y z => (Quarter.zout x y z : ℚ) := by
  by_cases h : x = 0
  · refine (Gram.center (univ.filter fun s : Fin 5 => s ≠ 0)
      fun s y => if y = s then 1 else 0).congr ?_
    revert x; decide +kernel
  · exact Gram.zero.congr fun y z => by simp [Quarter.zout, h]

end Gram

/-- For a fixed first word the kernel is a nonnegative combination of squares. -/
theorem gram_at3 (T : Table) (f : Word D) : Gram fun g h => (at3 T f g h : ℚ) := by
  let R (i : ℕ) : Gram fun g h : Word D => (dot (sig T f g i) (sig T f h i) : ℚ) := Gram.dot _
  let P (i : ℕ) : Gram fun p q : Word D × Bool =>
      (dot (sig T f p.1 (i + p.2.toNat)) (sig T f q.1 (i + q.2.toNat)) : ℚ) := Gram.dot _
  let U (l : Fin D) (p : Word D × Bool) : ℚ := color p.2 (f l) (p.1 l)
  let W (l : Fin D) (g : Word D) : ℚ := fresh (f l) (g l)
  have offU : ∀ l ∉ inner f, ∀ p, U l p = 0 := fun l hl p => by
    have : f l = 0 := by simpa [inner] using hl
    simp [U, color, this]
  have offW : ∀ l ∉ outer f, ∀ g, W l g = 0 := fun l hl g => by
    have : f l ≠ 0 := by simpa [outer] using hl
    simp [W, fresh, this]
  have zi (l : Fin D) : Gram fun g h : Word D => (zin (f l) (g l) (h l) : ℚ) :=
    (Gram.zin (f l)).comp fun g : Word D => g l
  have zo (l : Fin D) : Gram fun g h : Word D => (zout (f l) (g l) (h l) : ℚ) :=
    (Gram.zout (f l)).comp fun g : Word D => g l
  have ZI := Gram.sum univ fun l _ => zi l
  have ZO := Gram.sum univ fun l _ => zo l
  have lin := Gram.cen (inner f) U offU
  have lo := Gram.cen (outer f) W offW
  have cutI := Gram.cut (inner f) U offU (fun l p q => (zin (f l) (p.1 l) (q.1 l) : ℚ))
    (fun l => (zi l).comp Prod.fst) (fun p => bif p.2 then 1 else 0) (by
      intro l p q h
      have : zin (f l) (p.1 l) (q.1 l) ≠ 0 := by exact_mod_cast h
      simp only [inner, mem_filter, mem_univ, true_and, U]
      generalize f l = x, p.1 l = y, q.1 l = z, p.2 = c, q.2 = d at this
      revert x y z c d; decide +kernel)
  have cutO := Gram.cut (outer f) W offW (fun l g h => (zout (f l) (g l) (h l) : ℚ)) zo
    (fun _ => 1) (by
      intro l g h h0
      have : zout (f l) (g l) (h l) ≠ 0 := by exact_mod_cast h0
      simp only [outer, mem_filter, mem_univ, true_and, W]
      generalize f l = x, g l = y, h l = z at this
      revert x y z; decide +kernel)
  have all := ((((((((((((R 0).add ((P 1).mul lin).contract).add ((P 3).mul cutI).contract).add
    ((P 5).mul ((ZO.comp Prod.fst).mul lin)).contract).add ((R 7).mul lo)).add ((R 8).mul ZI)).add
    ((R 9).mul ZO)).add ((R 10).mul (ZI.mul lo))).add ((R 11).mul cutO)).add
    ((R 12).mul (Gram.offdiag _ zi))).add ((R 13).mul (ZI.mul ZO))).add
    ((R 14).mul (Gram.offdiag _ zo)))
  refine all.congr fun g h => ?_
  rw [at3_eq]
  simp only [pairing, colored, news, bothColored, bothNew, zins, zouts, U, W, Fintype.sum_bool,
    Bool.toNat_true, Bool.toNat_false, Bool.cond_true, Bool.cond_false]
  push_cast
  ring

theorem at3_nonneg {γ : Type*} (T : Table) (f : Word D) (s : Finset γ) (v : γ → Word D) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, at3 T f (v a) (v b) := by
  have := (gram_at3 T f).nonneg s v
  exact_mod_cast this

end Petals.Quarter
