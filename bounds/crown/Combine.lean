import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Petals

variable {t r L m n R J Bad E : ℝ}

private theorem profile_exceptions (ht : 1 ≤ t) (scale : t^14 ≤ r) :
    let ε := 1/t
    let τ := ε^3
    let δ := ε^17
    let η := ε^28
    4*r/τ^2 + 8*r/τ^3 + 8*δ*r^2/τ^4 + 32*η*r^2/(δ*τ^2) ≤ 52*r^2/t^5 := by
  dsimp only
  have ht0 : 0 < t := by linarith
  have hr : 0 < r := lt_of_lt_of_le (by positivity) scale
  have h11 : t^11 ≤ r := (pow_le_pow_right₀ ht (by decide : 11 ≤ 14)).trans scale
  field_simp
  linarith only [h11,scale]

private theorem profile_remainder (ht : 2000 ≤ t) (scale : t ≤ r)
    (hn : 0 ≤ n) (hR : 0 ≤ R)
    (rest : R*(r-1)^2 ≤ (1/t*r^2 + r)*n) :
    t*R ≤ 8*n := by
  have ht0 : 0 < t := by linarith
  have hr : 0 < r := by linarith
  have h1 : r^2 ≤ 4*(r-1)^2 := by nlinarith [show 4 ≤ r by linarith]
  have h2 : (1/t*r^2 + r)*t ≤ 2*r^2 := by
    field_simp
    linarith
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ t*R by positivity),
    mul_le_mul_of_nonneg_left rest ht0.le, mul_le_mul_of_nonneg_right h2 hn]

/-- Combine the cluster, remainder, locality and energy bounds at scale t.
Here J is the number of clusters and L bounds the profiles per cluster. -/
theorem combine_bounds (ht : 2000 ≤ t) (hL : 1 ≤ L) (scale : t^14*L ≤ r)
    (hn : 0 ≤ n) (hR : 0 ≤ R) (hJ : 0 ≤ J) :
    let ε := 1/t
    let c := ε^2/2
    let τ := ε^3
    let ρ := ε^3
    let δ := ε^17
    let η := ε^28
    J*c*r^2 ≤ m →
    R*(r-1)^2 ≤ (ε*r^2+r)*n →
    Bad ≤ J*(4*r/τ^2 + 8*r/τ^3 + 8*δ*r^2/τ^4 + 32*η*r^2/(δ*τ^2)) →
    (1-2*ε)*(m-R) ≤ E →
    E ≤ n + 2*r*J*L + 2*ρ^2*n/(τ*c) + 4/c*Bad + τ/c*m →
    m ≤ (1+2000/t)*n := by
  intro ε c τ ρ δ η clusters rest exceptions lower upper
  have ht1 : 1 ≤ t := by linarith only [ht]
  have ht0 : 0 < t := by linarith only [ht]
  have h14 : t^14 ≤ r :=
    (le_mul_of_one_le_right (by positivity) hL).trans scale
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h14
  have htr : t ≤ r :=
    (le_self_pow₀ ht1 (by decide : (14 : ℕ) ≠ 0)).trans h14
  have h3 : t^3*L ≤ r :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1 (by decide : 3 ≤ 14))
      (show 0 ≤ L by linarith only [hL])).trans scale
  have rest' := profile_remainder ht htr hn hR rest
  have clusters' : J*r^2 ≤ 2*t^2*m := by
    unfold c ε at clusters
    field_simp at clusters
    linarith only [clusters]
  have profiles : t*(2*r*J*L) ≤ 4*m := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht0)).mp
    linarith only [clusters', mul_le_mul_of_nonneg_left h3 (show 0 ≤ J*r by positivity)]
  have exc : t*(4/c*Bad) ≤ 832*m := by
    have budget : Bad ≤ J*(52*r^2/t^5) := exceptions.trans
      (mul_le_mul_of_nonneg_left (profile_exceptions ht1 h14) hJ)
    field_simp at budget
    unfold c ε
    field_simp
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht0)).mp
    linarith only [budget, clusters']
  have upper' : t*E ≤ t*n + 838*m + 4*n := by
    have smooth : t*(2*ρ^2*n/(τ*c)) = 4*n := by
      unfold ρ τ c ε
      field_simp; ring
    have small : t*(τ/c*m) = 2*m := by
      unfold τ c ε
      field_simp
    linarith only [mul_le_mul_of_nonneg_left upper ht0.le, profiles, smooth, exc, small]
  have lower' : (t-2)*(m-R) ≤ t*E := by
    unfold ε at lower
    field_simp at lower
    linarith only [lower]
  have gap : (t-840)*m ≤ (t+12)*n := by
    linarith only [lower', upper', rest', hR]
  apply (mul_le_mul_iff_right₀ (show 0 < t-840 by linarith only [ht])).mp
  apply gap.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  field_simp
  linarith only [ht]

end Petals
