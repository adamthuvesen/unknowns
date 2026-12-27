import five.Support
import five.Table

namespace Petals.Five
open Finset Four

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V} {i : Finset V}

/-- The number of edges in A that meet exactly k groups. -/
def kind (E : Finset (Finset V)) (x : V) (A : Finset (Finset V)) (k : ℕ) :=
  (A.filter fun f => meets E x f = k).card

theorem by_kind (uniform : ∀ h ∈ E, h.card = 5) (active : Active (degree E x))
    {A : Finset (Finset V)} (sub : A ⊆ kept E x) (h : ℕ → ℤ) :
    ∑ f ∈ A, h (meets E x f) = kind E x A 3 * h 3 + kind E x A 4 * h 4 + kind E x A 5 * h 5 := by
  have each (f : Finset V) (hf : f ∈ A) : h (meets E x f) =
      (if meets E x f = 3 then h 3 else 0) + (if meets E x f = 4 then h 4 else 0) +
      (if meets E x f = 5 then h 5 else 0) := by
    have up := meets_le uniform (sub hf)
    have lo := (kept_facts (sub hf)).2.2
    have : meets E x f = 3 ∨ meets E x f = 4 ∨ meets E x f = 5 := by
      unfold Active at active; omega
    rcases this with h | h | h <;> simp [h]
  rw [sum_congr rfl each, sum_add_distrib, sum_add_distrib]
  simp only [← sum_filter, sum_const, nsmul_eq_mul, kind]

theorem kind_zero (A : Finset (Finset V)) (sub : A ⊆ kept E x) {k : ℕ}
    (h : k + 4 < degree E x) : kind E x A k = 0 := by
  unfold kind
  rw [card_eq_zero, filter_eq_empty_iff]
  intro f hf eq
  have := (kept_facts (sub hf)).2.2
  omega

theorem kernel_sum (uniform : ∀ h ∈ E, h.card = 5) (active : Active (degree E x))
    {A : Finset (Finset V)} (sub : A ⊆ kept E x) :
    ∑ f ∈ A, ∑ g ∈ A, kernel E x f g =
      scale (degree E x) * ∑ i ∈ arms E x, (misses A i : ℤ)^2 -
      slackPart (degree E x) (kind E x A 3) (kind E x A 4) (kind E x A 5) := by
  unfold kernel
  simp only [sum_sub_distrib, ← mul_sum]
  rw [joint_sum]
  congr 1
  have inner (f : Finset V) := by_kind uniform active sub
    (fun l => slack (degree E x) (meets E x f) l)
  simp_rw [inner]
  rw [by_kind uniform active sub (fun k => (kind E x A 3 : ℤ) * slack (degree E x) k 3 +
    kind E x A 4 * slack (degree E x) k 4 + kind E x A 5 * slack (degree E x) k 5)]
  unfold slackPart
  rcases active with h | h | h <;> rw [h] <;> simp [slack]; ring

/-- The number of kept edges and the number of misses, by kind. -/
theorem kind_counts (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E)
    (active : Active (degree E x)) {A : Finset (Finset V)} (sub : A ⊆ kept E x) :
    kind E x A 3 + kind E x A 4 + kind E x A 5 = A.card ∧
    ∑ i ∈ arms E x, misses A i =
      missed (degree E x) (kind E x A 3) (kind E x A 4) (kind E x A 5) := by
  constructor
  · have := by_kind uniform active sub (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.symm
  · have := miss_sum lin sub
    rw [by_kind uniform active sub (fun k => (degree E x : ℤ) - k)] at this
    have cast : (missed (degree E x) (kind E x A 3) (kind E x A 4) (kind E x A 5) : ℤ) =
        kind E x A 3 * ((degree E x : ℤ) - (3:ℕ)) + kind E x A 4 * ((degree E x : ℤ) - (4:ℕ)) +
        kind E x A 5 * ((degree E x : ℤ) - (5:ℕ)) := by
      unfold missed
      rcases active with h | h | h <;> rw [h] <;> push_cast <;> ring
    rw [← cast] at this
    exact_mod_cast this

theorem local_sub (E : Finset (Finset V)) (x y : V) : arms (kept E x) y ⊆ kept E x :=
  filter_subset _ _

/-- Sum the chord inequality for a list of integers between L and U. -/
theorem chord {I : Type*} (A : Finset I) (a : I → ℕ) (L U : ℕ)
    (range : ∀ i ∈ A, L ≤ a i ∧ a i ≤ U) :
    ∑ i ∈ A, (a i : ℤ)^2 ≤ (((L+U) * ∑ i ∈ A, a i : ℕ) : ℤ) - (A.card*(L*U) : ℕ) := by
  have each (i : I) (hi : i ∈ A) : (a i : ℤ)^2 ≤ (L+U : ℤ) * a i - L*U := by
    obtain ⟨lo, up⟩ := range i hi
    have : 0 ≤ ((a i : ℤ) - L) * (U - a i) := Int.mul_nonneg (by omega) (by omega)
    linarith only [this]
  have := sum_le_sum each
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at this
  push_cast
  exact this

theorem cost_bound (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E)
    (active : Active (degree E x)) (hi : i ∈ arms E x) (hy : y ∈ i.erase x)
    (small : Bool) (bound : small = true → ∀ j ∈ arms E x, j ≠ i → p E x y j ≤ 4) :
    entry (degree E x) (t E x y) small ≤ cost E x y := by
  let A := arms (kept E x) y
  let B := (arms E x).erase i
  let U := if small then min (t E x y) 4 else t E x y
  have sub : A ⊆ kept E x := local_sub E x y
  have size : B.card = degree E x - 1 := card_erase_of_mem hi
  have range (j : Finset V) (hj : j ∈ B) : t E x y - 4 ≤ p E x y j ∧ p E x y j ≤ U := by
    obtain ⟨ji, hj⟩ := mem_erase.mp hj
    have out : y ∉ j.erase x := disjoint_left.mp (arm_pair lin x hi hj ji.symm) hy
    obtain ⟨a, b⟩ := group_hits uniform lin hj out
    refine ⟨Nat.sub_le_iff_le_add.mpr b, ?_⟩
    unfold U
    split
    · rename_i h
      exact le_min a (bound h j hj ji)
    · exact a
  have zero : p E x y i = 0 := by
    unfold p misses
    rw [card_eq_zero, filter_eq_empty_iff]
    intro f hf d
    exact disjoint_left.mp d (mem_of_mem_erase hy) (mem_filter.mp hf).2
  have squares := chord B (p E x y) _ _ range
  have bot := card_nsmul_le_sum B (p E x y) _ fun j hj => (range j hj).1
  have top := sum_le_card_nsmul B (p E x y) _ fun j hj => (range j hj).2
  obtain ⟨count, total⟩ := kind_counts uniform lin active sub
  change _ = t E x y at count
  change ∑ j ∈ arms E x, p E x y j = _ at total
  rw [← add_sum_erase _ _ hi, zero, zero_add] at total
  change ∑ j ∈ B, p E x y j = _ at total
  rw [size, total] at squares
  rw [size, total, Nat.nsmul_eq_mul] at bot top
  have value : cost E x y = linearPart (degree E x) (kind E x A 3) (kind E x A 4) (kind E x A 5) -
      (scale (degree E x) * ∑ j ∈ B, (p E x y j : ℤ)^2 -
        slackPart (degree E x) (kind E x A 3) (kind E x A 4) (kind E x A 5)) := by
    unfold cost
    rw [by_kind uniform active sub, kernel_sum uniform active sub]
    change _ - (_ * ∑ j ∈ arms E x, (p E x y j : ℤ)^2 - _) = _
    rw [← add_sum_erase _ _ hi, zero]
    simp [linearPart, B]
  have first (h : 8 ≤ degree E x) : kind E x A 3 = 0 := kind_zero A sub (by omega)
  have second (h : degree E x = 9) : kind E x A 4 = 0 := kind_zero A sub (by omega)
  have big : t E x y ≤ 12 := by
    rw [← count] at bot ⊢
    unfold missed at bot
    rcases active with h | h | h <;> rw [h] at bot first <;> omega
  have range : 7 ≤ degree E x ∧ degree E x ≤ 9 := by unfold Active at active; omega
  have table := checkEntry ⟨degree E x - 7, by omega⟩ small ⟨kind E x A 3, by omega⟩
    (fun h => first (by dsimp only at h; omega)) ⟨kind E x A 4, by omega⟩
    (fun h => second (by dsimp only at h; omega)) ⟨kind E x A 5, by omega⟩
  simp only [Nat.sub_add_cancel range.1, count] at table
  have table := table bot top
  have pos : 0 ≤ scale (degree E x) := by unfold scale; split <;> decide
  have := mul_le_mul_of_nonneg_left squares pos
  rw [value]
  linarith only [table, this]

end Petals.Five
