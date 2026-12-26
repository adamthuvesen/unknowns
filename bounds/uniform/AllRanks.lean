import uniform.TripleAverage
import uniform.Finite
import four.Four

namespace Uniform
open Petals
variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}

/-- A second proof of the known bound for 3-uniform families. -/
theorem triples (uniform : ∀ e ∈ E, e.card = 3) (lin : Linear E) (free : CrownFree E) :
    2 * E.card ≤ 3 * (Fintype.card V - highCount E 3) := by
  apply finite_succ (q := 2) le_rfl uniform lin free
  intro F O S u l c P
  have b := triple_ordinary u l c P
  norm_num at b ⊢
  exact b

theorem all_ranks {r : ℕ} (hr : 3 ≤ r) (uniform : ∀ e ∈ E, e.card = r)
    (lin : Linear E) (free : CrownFree E) :
    2 * E.card ≤ 3 * (Fintype.card V - highCount E r) := by
  rcases Nat.eq_or_lt_of_le hr with h|h
  · subst r
    exact triples uniform lin free
  rcases Nat.eq_or_lt_of_le (show 4 ≤ r by omega) with g|g
  · subst r
    have := Petals.Four.four_crown uniform lin free
    omega
  exact three_halves (by omega) uniform lin free

#print axioms triples
#print axioms all_ranks
end Uniform

open Lean in
run_elab
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← collectAxioms ``Uniform.all_ranks do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
