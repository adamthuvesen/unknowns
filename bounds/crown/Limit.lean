import crown.FiniteBound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
namespace Petals

/-- A single threshold works for every finite vertex type and every
linear r-uniform hypergraph omitting the 3-crown. -/
theorem asymptotic_crown {ε : ℝ} (pos : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
      (∀ e ∈ E, e.card = r) → Linear E → CrownFree E →
      (E.card : ℝ) ≤ (1+ε)*((Fintype.card V - highCount E r : ℕ) : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2000/ε)
  let t := max 2000 k
  have ht : 2000 ≤ t := le_max_left _ _
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ratio : 2000/(t:ℝ) ≤ ε := by
    rw [div_le_iff₀ tp, mul_comm]
    exact (div_le_iff₀ pos).mp (hk.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨max 3 (threshold t),?_⟩
  intro r hr V _ _ E uniform lin free
  exact (crown_bound ht ((le_max_left _ _).trans hr)
    ((le_max_right _ _).trans hr) uniform lin free).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right ratio _) (Nat.cast_nonneg _))
end Petals

#print axioms Petals.asymptotic_crown
#print axioms Petals.crown_bound
