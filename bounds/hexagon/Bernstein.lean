import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

set_option maxHeartbeats 1500000
open Real Finset
namespace Hexagon

/-- The box test, valid for any finite convex combination. -/
theorem box {I : Type} [Fintype I] (w D Q : I → ℝ)
    (wn : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1)
    (tests : ∀ i, max (Q i) 0 ^ 3 ≤ D i) :
    max (∑ i, w i * Q i) 0 ^ 3 ≤ ∑ i, w i * D i := by
  let a := max (∑ i, w i * Q i) 0
  have ha : 0 ≤ a := le_max_right _ _
  have bound : ∀ i, 3*a^2*Q i - 2*a^3 ≤ D i := by
    intro i
    let b := max (Q i) 0
    have hb : 0 ≤ b := le_max_right _ _
    have hq : Q i ≤ b := le_max_left _ _
    have h : b^3 ≤ D i := tests i
    linarith only [h, mul_nonneg (sq_nonneg (b-a)) (show 0 ≤ b+2*a by positivity),
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hq)]
  have sum := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (bound i) (wn i))
  have eq : ∀ i, w i*(3*a^2*Q i - 2*a^3) = 3*a^2*(w i*Q i)-w i*(2*a^3) :=
    fun i => by ring
  simp only [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, one, one_mul] at sum
  change a^3 ≤ _
  rcases max_choice (∑ i, w i * Q i) (0:ℝ) with h | h
  · have hh : a = ∑ i, w i * Q i := h
    rw [← hh] at sum
    linarith
  · have hh : a = 0 := h
    rw [hh] at sum ⊢
    simpa using sum

noncomputable def cubic (a b c d t : ℝ) :=
  a*(1-t)^3 + 3*b*t*(1-t)^2 + 3*c*t^2*(1-t) + d*t^3

theorem splitLeft (a b c d t : ℝ) :
    cubic (8*a) (4*(a+b)) (2*(a+2*b+c)) (a+3*(b+c)+d) t =
    8*cubic a b c d (t/2) := by
  unfold cubic
  ring

theorem splitRight (a b c d t : ℝ) :
    cubic (a+3*(b+c)+d) (2*(b+2*c+d)) (4*(c+d)) (8*d) t =
    8*cubic a b c d ((1+t)/2) := by
  unfold cubic
  ring

theorem monomials (t : ℝ) :
    cubic 3 3 3 3 t = 3 ∧ cubic (-3) (-1) 1 3 t = 3*(2*t-1) ∧
    cubic 3 (-1) (-1) 3 t = 3*(2*t-1)^2 ∧
    cubic (-3) 3 (-3) 3 t = 3*(2*t-1)^3 := by
  unfold cubic
  refine ⟨?_,?_,?_,?_⟩ <;> ring

#print axioms box
#print axioms splitLeft
#print axioms splitRight
#print axioms monomials
end Hexagon
