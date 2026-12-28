import quarter.Positive
import quarter.Check

namespace Petals.Quarter
open Finset

variable {D : ℕ}

private theorem tally_zero (f g : Word D) (i : Fin 15)
    (hi : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 8 ∧ i ≠ 9) : tally (fun l => cls 0 (f l) (g l)) i = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun l _ => ?_)
  change ¬ cls 0 (f l) (g l) = i
  generalize f l = y, g l = w
  revert i y w; decide +kernel

/-- The counts of a pattern that only depends on two words. -/
private theorem tally_two (f g : Word D) (σ : Fin 15 → Fin 15) (φ : Fin D → Fin 15)
    (e : ∀ l, φ l = σ (cls 0 (f l) (g l))) (j : Fin 15) :
    let c := tally fun l => cls 0 (f l) (g l)
    tally φ j = c 0 * (if σ 0 = j then 1 else 0) + c 2 * (if σ 2 = j then 1 else 0) +
      c 3 * (if σ 3 = j then 1 else 0) + c 8 * (if σ 8 = j then 1 else 0) +
      c 9 * (if σ 9 = j then 1 else 0) := by
  intro c
  have z (i) (hi) : c i = 0 := tally_zero f g i hi
  have := tally_sum (fun l => cls 0 (f l) (g l)) fun i => if σ i = j then 1 else 0
  rw [tally, card_filter, sum_congr rfl fun l _ => by rw [e l], this]
  change ∑ i, c i * _ = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change c 0 * _ + (c 1 * _ + (c 2 * _ + (c 3 * _ + (c 4 * _ + (c 5 * _ + (c 6 * _ + (c 7 * _ +
    (c 8 * _ + (c 9 * _ + (c 10 * _ + (c 11 * _ + (c 12 * _ + (c 13 * _ + (c 14 * _ + 0)))))))))))))) = _
  rw [z 1 (by decide), z 4 (by decide), z 5 (by decide), z 6 (by decide), z 7 (by decide),
    z 10 (by decide), z 11 (by decide), z 12 (by decide), z 13 (by decide), z 14 (by decide)]
  simp only [zero_mul, zero_add, add_zero, ← add_assoc]
  rfl

theorem at3_couple (T : Table) (f g : Word D) :
    let c := tally fun l => cls 0 (f l) (g l)
    at3 T f f g + at3 T f g f + at3 T g f f + at3 T (fun _ => 0) f g =
      couple T (c 0) (c 2) (c 3) (c 8) (c 9) := by
  intro c
  have h1 := tally_two f g ![0,0,4,3,0,0,0,0,10,11,0,0,0,0,0] (fun l => cls (f l) (f l) (g l))
    fun l => by generalize f l = y, g l = z; revert y z; decide
  have h2 := tally_two f g ![0,0,6,2,0,0,0,0,10,12,0,0,0,0,0] (fun l => cls (f l) (g l) (f l))
    fun l => by generalize f l = y, g l = z; revert y z; decide
  have h3 := tally_two f g ![0,0,8,1,0,0,0,0,10,13,0,0,0,0,0] (fun l => cls (g l) (f l) (f l))
    fun l => by generalize f l = y, g l = z; revert y z; decide
  have z (i) (hi) : c i = 0 := tally_zero f g i hi
  simp only [at3, couple, h1, h2, h3]
  change _ + kernel T (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11)
    (c 12) (c 13) (c 14) = _
  rw [z 1 (by decide), z 4 (by decide), z 5 (by decide), z 6 (by decide), z 7 (by decide),
    z 10 (by decide), z 11 (by decide), z 12 (by decide), z 13 (by decide), z 14 (by decide)]
  simp [c]

/-- The number of lines on which two words are both nonzero. -/
def common (f g : Word D) : ℕ := (univ.filter fun l => f l ≠ 0 ∧ g l ≠ 0).card

/-- The number of lines on which two words have the same nonzero symbol. -/
def agree (f g : Word D) : ℕ := (univ.filter fun l => f l ≠ 0 ∧ g l = f l).card

def met (f : Word D) : ℕ := (inner f).card

theorem counts_two (f g : Word D) :
    let c := tally fun l => cls 0 (f l) (g l)
    c 0 + c 2 + c 3 + c 8 + c 9 = D ∧ met f = c 2 + c 8 + c 9 ∧ met g = c 3 + c 8 + c 9 ∧
      common f g = c 8 + c 9 ∧ common g f = c 8 + c 9 ∧ agree f g = c 8 ∧ agree g f = c 8 := by
  intro c
  have z (i) (hi) : c i = 0 := tally_zero f g i hi
  have T (F) (inv) := total (M := ℕ) F inv (fun _ => 0) f g (c := c) rfl
  have h1 := T (fun _ _ _ => 1) (by decide)
  have h2 := T (fun _ y _ => if y ≠ 0 then 1 else 0) (by decide)
  have h3 := T (fun _ _ z => if z ≠ 0 then 1 else 0) (by decide)
  have h4 := T (fun _ y z => if y ≠ 0 ∧ z ≠ 0 then 1 else 0) (by decide)
  have h5 := T (fun _ y z => if y ≠ 0 ∧ z = y then 1 else 0) (by decide)
  have h6 := T (fun _ y z => if z ≠ 0 ∧ y ≠ 0 then 1 else 0) (by decide)
  have h7 := T (fun _ y z => if z ≠ 0 ∧ y = z then 1 else 0) (by decide)
  simp only [met, inner, common, agree, card_filter]
  rw [h2, h3, h4, h5, h6, h7]
  rw [z 1 (by decide), z 4 (by decide), z 5 (by decide), z 6 (by decide), z 7 (by decide),
    z 10 (by decide), z 11 (by decide), z 12 (by decide), z 13 (by decide), z 14 (by decide)] at *
  simp at h1 ⊢
  omega

theorem counts_three (f g h : Word D) :
    let c := tally fun l => cls (f l) (g l) (h l)
    c 0+c 1+c 2+c 3+c 4+c 5+c 6+c 7+c 8+c 9+c 10+c 11+c 12+c 13+c 14 = D ∧
      met f = c 1+c 4+c 5+c 6+c 7+c 10+c 11+c 12+c 13+c 14 ∧
      met g = c 2+c 4+c 5+c 8+c 9+c 10+c 11+c 12+c 13+c 14 ∧
      met h = c 3+c 6+c 7+c 8+c 9+c 10+c 11+c 12+c 13+c 14 ∧
      common f g = c 4+c 5+c 10+c 11+c 12+c 13+c 14 ∧ agree f g = c 4+c 10+c 11 ∧
      common f h = c 6+c 7+c 10+c 11+c 12+c 13+c 14 ∧ agree f h = c 6+c 10+c 12 ∧
      agree g h = c 8+c 10+c 13 := by
  intro c
  have T (F) (inv) := total (M := ℕ) F inv f g h (c := c) rfl
  have h1 := T (fun _ _ _ => 1) (by decide)
  have h2 := T (fun x _ _ => if x ≠ 0 then 1 else 0) (by decide)
  have h3 := T (fun _ y _ => if y ≠ 0 then 1 else 0) (by decide)
  have h4 := T (fun _ _ z => if z ≠ 0 then 1 else 0) (by decide)
  have h5 := T (fun x y _ => if x ≠ 0 ∧ y ≠ 0 then 1 else 0) (by decide)
  have h6 := T (fun x y _ => if x ≠ 0 ∧ y = x then 1 else 0) (by decide)
  have h7 := T (fun x _ z => if x ≠ 0 ∧ z ≠ 0 then 1 else 0) (by decide)
  have h8 := T (fun x _ z => if x ≠ 0 ∧ z = x then 1 else 0) (by decide)
  have h9 := T (fun _ y z => if y ≠ 0 ∧ z = y then 1 else 0) (by decide)
  simp only [met, inner, common, agree, card_filter]
  rw [h2, h3, h4, h5, h6, h7, h8, h9]
  simp at h1 ⊢
  omega

/-- Turning three words shifts the patterns. -/
theorem tally_turn (f g h : Word D) :
    let c := tally fun l => cls (f l) (g l) (h l)
    (tally fun l => cls (g l) (h l) (f l)) = ![c 0, c 2, c 3, c 1, c 8, c 9, c 4, c 5, c 6, c 7,
      c 10, c 13, c 11, c 12, c 14] := by
  intro c
  have key (i j : Fin 15) (h' : ∀ x y z, cls x y z = i ↔ cls y z x = j) :
      tally (fun l => cls (g l) (h l) (f l)) j = c i :=
    congrArg card (filter_congr fun l _ => (h' _ _ _).symm)
  funext j
  have : ∀ j : Fin 15, tally (fun l => cls (g l) (h l) (f l)) j =
      c (![0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 13, 11, 12, 14] j) := by
    intro j; refine key _ j ?_; revert j; decide +kernel
  rw [this]; revert j; simp [Fin.forall_fin_succ]

end Petals.Quarter
