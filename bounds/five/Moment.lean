import four.Support

/-!
Two facts about sums over pairs of edges, for sets of any size.

`pair_moment` accepts any pair weight that is nonpositive on disjoint pairs.
A stronger local condition on the edges can be used by changing only this weight.
-/

namespace Petals.Five
open Finset Four

variable {V : Type*} [DecidableEq V]

theorem incidence (A : Finset (Finset V)) (U : Finset V) (h : Finset V → ℤ) :
    ∑ y ∈ U, ∑ f ∈ arms A y, h f = ∑ f ∈ A, ((f ∩ U).card : ℤ) * h f := by
  simp only [arms, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, inter_comm]

/-- Distinct edges share at most one point, so a pair weight summed over all points
is at least its sum over all pairs, plus r − 1 extra copies of the diagonal. -/
theorem pair_moment [Fintype V] {A : Finset (Finset V)} {r : ℕ}
    (uniform : ∀ f ∈ A, f.card = r) (lin : Linear A) (κ : Finset V → Finset V → ℤ)
    (apart : ∀ f ∈ A, ∀ g ∈ A, Disjoint f g → κ f g ≤ 0) :
    (∑ f ∈ A, ∑ g ∈ A, κ f g) + ((r : ℤ)-1) * ∑ f ∈ A, κ f f ≤
      ∑ y, ∑ f ∈ arms A y, ∑ g ∈ arms A y, κ f g := by
  have swap : ∑ y, ∑ f ∈ arms A y, ∑ g ∈ arms A y, κ f g =
      ∑ f ∈ A, ∑ g ∈ A, ((f ∩ g).card : ℤ) * κ f g := by
    simp only [arms, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_comm]
    apply sum_congr rfl
    intro g _
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
  rw [swap, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro f hf
  have rest : ∑ g ∈ A.erase f, κ f g ≤ ∑ g ∈ A.erase f, ((f ∩ g).card : ℤ) * κ f g := by
    apply sum_le_sum
    intro g hg
    obtain ⟨ne, mem⟩ := mem_erase.mp hg
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (lin f hf g mem ne.symm) with h | h
    · have := apart f hf g mem (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h))
      simpa [h] using this
    · simp [h]
  rw [← add_sum_erase _ _ hf, ← add_sum_erase _ (fun g => ((f ∩ g).card : ℤ) * κ f g) hf,
    inter_self, uniform f hf]
  linarith only [rest]

end Petals.Five
