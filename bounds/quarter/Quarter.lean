import quarter.Reduction
import quarter.Nine

namespace Petals.Quarter
open Finset Four

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}

/-- The factor 5/4 follows from one inequality at the points in exactly seven sets and one at
the points in exactly eight sets. Whether both always hold is open. -/
theorem quarter_of_seven_eight (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E)
    (free : CrownFree E)
    (seven : ∀ x, degree E x = 7 → ∑ y ∈ neighbors E x, excess (degree E y) ≤ 32)
    (eight : ∀ x, degree E x = 8 → ∑ y ∈ neighbors E x, excess (degree E y) ≤ 29) :
    4*E.card ≤ 5*(Fintype.card V - highCount E 5) :=
  quarter_of_sparse uniform lin free fun x => ⟨seven x, eight x, nine uniform lin free⟩

/-- 4m ≤ 5(n − s) if no point lies in exactly seven or eight sets. Here s counts the points in
at least ten sets. -/
theorem quarter_of_gap (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E)
    (gap : ∀ x, degree E x ≠ 7 ∧ degree E x ≠ 8) :
    4*E.card ≤ 5*(Fintype.card V - highCount E 5) :=
  quarter_of_seven_eight uniform lin free (fun x h => absurd h (gap x).1)
    fun x h => absurd h (gap x).2

end Petals.Quarter

#print axioms Petals.Quarter.quarter_of_seven_eight
#print axioms Petals.Quarter.quarter_of_gap
