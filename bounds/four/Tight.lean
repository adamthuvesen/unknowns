import four.Four

namespace Petals.Four
open Finset

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

/-- At equality there are no isolated points and each edge has degrees 4,4,4,≥8. -/
theorem tight [Fintype V] (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) (free : CrownFree E)
    (eq : 3*E.card = 4*(Fintype.card V - highCount E 4)) :
    (∀ x, degree E x = 4 ∨ 8 ≤ degree E x) ∧
    (∀ e ∈ E, (e.filter (fun x => 8 ≤ degree E x)).card = 1) := by
  obtain ⟨covered, edges⟩ := (finish uniform lin free (fun _ dx => upper uniform lin free dx)
    (fun _ he => lower uniform lin free he)).2 eq
  refine ⟨fun x => ?_, fun e he => (edges e he).2⟩
  obtain ⟨e, he⟩ := card_pos.mp (covered x)
  exact (edges e (mem_filter.mp he).1).1 x (mem_filter.mp he).2

end Petals.Four
#print axioms Petals.Four.tight
