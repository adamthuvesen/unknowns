import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Petals

/-- Conditions for the cluster extraction, weak neighbourhood estimate,
rare-cluster estimate, locality list and profile bins at the chosen scale. -/
theorem scale_parameters {t r : ℝ} (ht : 2000 ≤ t) (scale : t^14 ≤ r) :
    let ε := 1/t
    let c := ε^2/2
    let τ := ε^3
    let ρ := ε^3
    let δ := ε^17
    let η := ε^28
    0 < ε ∧ ε ≤ 1 ∧ 0 < r ∧ r+1 ≤ ε*(c*r^2) ∧ 4 ≤ τ*r ∧
      2*δ*r^2 + 2*r < (1-2*ε)*(c*r^2) ∧ 0 ≤ 1-2*ε ∧
      1+4/(δ*η) ≤ 1+4*t^45 ∧ (1+2*t^3)*ρ > 2 := by
  let ε := 1/t
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hr1 : 1 ≤ r := (one_le_pow₀ ht1).trans scale
  have hr : 0 < r := by linarith
  have he : 0 < ε := by unfold ε; positivity
  have small : ε < 1/7 := by unfold ε; field_simp; linarith
  have he1 : ε ≤ 1 := by linarith
  have four : 4 ≤ ε^3*r := by
    have h4 : t^4 ≤ r := (pow_le_pow_right₀ ht1 (by decide : 4 ≤ 14)).trans scale
    unfold ε
    field_simp
    linarith only [h4, mul_le_mul_of_nonneg_right (show 4 ≤ t by linarith) (pow_nonneg ht0.le 3)]
  have allowance : 4*r ≤ ε^3*r^2 := by
    simpa only [mul_assoc, ← sq] using mul_le_mul_of_nonneg_right four hr.le
  refine ⟨he, he1, hr, ?_, four, ?_, ?_, ?_, ?_⟩
  · change r+1 ≤ ε*(ε^2/2*r^2)
    linarith only [allowance, hr1]
  · change 2*ε^17*r^2 + 2*r < (1-2*ε)*(ε^2/2*r^2)
    have hδ := pow_le_pow_of_le_one he.le he1 (by decide : 3 ≤ 17)
    linarith only [allowance, mul_le_mul_of_nonneg_right hδ (sq_nonneg r),
      mul_lt_mul_of_pos_right small (show 0 < ε^2*r^2 by positivity)]
  · change 0 ≤ 1-2*ε
    linarith only [small]
  · exact le_of_eq (by field_simp)
  · field_simp
    linarith

end Petals
