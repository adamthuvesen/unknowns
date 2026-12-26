import crown.Profile

namespace Petals
open Finset
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {S : Finset V}

theorem pairs_of_edges (lin : Linear E) :
    ∑ x ∈ S, (degree E x : ℝ) * (degree E x - 1 : ℝ) ≤ (E.card : ℝ)^2 := by
  have one (x : V) :
      (degree E x : ℝ) * (degree E x - 1 : ℝ) =
      ∑ e ∈ E, ∑ f ∈ E, if e ≠ f ∧ x ∈ e ∧ x ∈ f then (1:ℝ) else 0 := by
    let A := E.filter (x ∈ ·)
    have row (e : Finset V) (he : e ∈ E) :
        (∑ f ∈ E, if e ≠ f ∧ x ∈ e ∧ x ∈ f then (1:ℝ) else 0) =
        if x ∈ e then (A.card : ℝ)-1 else 0 := by
      by_cases hx : x ∈ e
      · have ae : e ∈ A := mem_filter.mpr ⟨he,hx⟩
        have eq : E.filter (fun f => e ≠ f ∧ x ∈ e ∧ x ∈ f) = A.erase e := by
          ext f
          simp [A,hx,ne_comm, and_comm, and_assoc]
        rw [← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one, ite_eq_left hx,
          card_erase_of_mem ae, Nat.cast_sub (card_pos.mpr ⟨e,ae⟩), Nat.cast_one]
      · simp [hx]
    rw [sum_congr rfl row, ← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp_rw [one]
  rw [sum_comm]
  calc
    _ ≤ ∑ _e ∈ E, ∑ _f ∈ E, (1:ℝ) := by
      apply sum_le_sum
      intro e he
      rw [sum_comm]
      apply sum_le_sum
      intro f hf
      by_cases h : e = f
      · simp [h]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_le_card (show S.filter (fun x => e ≠ f ∧ x ∈ e ∧ x ∈ f) ⊆ e ∩ f from
        fun x hx => mem_inter.mpr (mem_filter.mp hx).2.2)).trans (lin e he f hf h)
    _ = _ := by simp [sq]

theorem high_multiplicity (lin : Linear E) {r τ : ℝ} (big : 4 ≤ τ*r)
    (many : ∀ x ∈ S, τ*r/2 ≤ (degree E x : ℝ)) :
    (S.card : ℝ) * (τ*r)^2 ≤ 8*(E.card : ℝ)^2 := by
  calc
    _ = ∑ _x ∈ S, (τ*r)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, 8*((degree E x : ℝ)*(degree E x - 1 : ℝ)) := by
      apply sum_le_sum
      intro x hx
      have h := many x hx
      have hp : (0 : ℝ) ≤ τ*r := by linarith
      have m := mul_le_mul h (show τ*r/4 ≤ (degree E x : ℝ)-1 by linarith)
        (by positivity) (by positivity)
      linarith
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (pairs_of_edges lin) (by norm_num)

theorem rare_union {ι : Type*} (J : Finset ι) (G : ι → Finset (Finset V)) (U : ι → Finset V)
    {r τ δ η : ℝ} (hr : 0 < r) (ht : 0 < τ) (hd : 0 < δ) (he : 0 < η)
    (big : 4 ≤ τ*r) (lin : ∀ i ∈ J, Linear (G i))
    (many : ∀ i ∈ J, ∀ x ∈ U i, τ*r/2 ≤ (degree (G i) x : ℝ))
    (rare : ∀ i ∈ J, ((G i).card : ℝ) ≤ η*r^2)
    (total : ∑ i ∈ J, ((G i).card : ℝ) ≤ 4*r^2/δ) :
    ((J.biUnion U).card : ℝ) ≤ 32*η*r^2/(δ*τ^2) := by
  apply (mul_le_mul_iff_left₀ (show 0 < (τ*r)^2 by positivity)).mp
  calc
    _ ≤ (∑ i ∈ J, ((U i).card : ℝ)) * (τ*r)^2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ i ∈ J, 8*(η*r^2)*((G i).card : ℝ) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      refine (high_multiplicity (lin i hi) big (many i hi)).trans ?_
      rw [sq ((G i).card : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rare i hi)
        (by norm_num)) (by positivity)
    _ ≤ 8*(η*r^2)*(4*r^2/δ) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left total (by positivity)
    _ = _ := by field_simp; ring
end Petals
