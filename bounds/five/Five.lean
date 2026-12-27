import five.Edge
import five.Upper

namespace Petals.Five
open Finset Four

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}

/-- For each vertex, the total transfer across its edges is nonpositive. -/
private theorem balanced (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E)
    (free : CrownFree E) (x : V) : ∑ e ∈ arms E x, transfer E x e ≤ 0 := by
  by_cases active : Active (degree E x)
  · have total := upper uniform lin free active
    unfold neighbors at total
    rw [sum_biUnion (arm_pair lin x)] at total
    simp only [transfer, ite_eq_left active]
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos ?_ (sub_nonpos.mpr total)
    unfold factor; split <;> [decide; split] <;> decide
  · simp [transfer, active]

private theorem budget_point (d : ℕ) : (d : ℤ) * pay d ≤ if 2*5 ≤ d then 0 else 10400 := by
  by_cases h : d < 10
  · rw [pay, ite_eq_left h, ite_eq_right (by omega)]
    exact_mod_cast Nat.mul_div_le 10400 d
  · rw [pay, ite_eq_right h, ite_eq_left (by omega), mul_zero]

/-- Five-element sets that pairwise share at most one point and contain no 3-crown:
10m ≤ 13(n − s), where s counts the points in at least ten sets. -/
theorem five_crown (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E) :
    10*E.card ≤ 13*(Fintype.card V - highCount E 5) := by
  have edges := card_nsmul_le_sum E _ _ fun e he => edge_bound uniform lin free he
  have points (x : V) : ∑ e ∈ arms E x, (pay (degree E x) + transfer E x e) ≤
      if 2*5 ≤ degree E x then 0 else 10400 := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    exact (add_le_of_nonpos_right (balanced uniform lin free x)).trans (budget_point _)
  have swap : ∑ e ∈ E, ∑ x ∈ e, (pay (degree E x) + transfer E x e) =
      ∑ x, ∑ e ∈ arms E x, (pay (degree E x) + transfer E x e) := by
    simp only [arms, sum_filter]
    rw [sum_comm (s := univ)]
    simp only [sum_ite_mem, univ_inter]
  have total := (edges.trans swap.le).trans (sum_le_sum fun x _ => points x)
  have partition := card_filter_add_card_filter_not (s := univ) (fun x => 2*5 ≤ degree E x)
  rw [card_univ] at partition
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, nsmul_eq_mul] at total
  unfold highCount
  omega

end Petals.Five

#print axioms Petals.Five.five_crown
