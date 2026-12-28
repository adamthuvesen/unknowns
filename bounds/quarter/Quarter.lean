import quarter.Load
import quarter.Nine
import quarter.Seven
import quarter.Eight

namespace Petals.Quarter
open Finset Four

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

private theorem loads (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E)
    {D : ℕ} (hD : 7 ≤ D) {C : Cert} {b M : ℤ} (fits : Fits C D b M) {x : V}
    (dx : degree E x = D) : ∑ e ∈ arms E x, load E b (e.erase x) ≤ M := by
  obtain ⟨ln, c, H, sum⟩ := exists_chart uniform lin dx
  rw [sum]
  exact H.load_bound uniform lin free hD fits

theorem sparse (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E) :
    Sparse E := fun _ =>
  ⟨loads uniform lin free (by decide) seven_fits, loads uniform lin free (by decide) eight_fits,
    nine uniform lin free⟩

/-- Five-element sets without a 3-crown, any two with at most one common point: 4m ≤ 5(n − s),
where s counts the points in at least ten sets. -/
theorem quarter [Fintype V] (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E)
    (free : CrownFree E) : 4*E.card ≤ 5*(Fintype.card V - highCount E 5) :=
  quarter_of_sparse uniform lin free (sparse uniform lin free)

end Petals.Quarter

#print axioms Petals.Quarter.quarter
