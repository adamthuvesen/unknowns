import hexagon.Verified
import hexagon.Computed

namespace Hexagon

theorem certificate : Weighted.Certificate :=
  Grid.Factor.certificate Grid.Factor.verified

/-- Count each edge twice in the adjacency matrix. The parameter r is the
nonnegative cube root of the vertex count, including the empty graph. -/
theorem bound {V : Type} [Fintype V] {adj : V → V → Prop}
    (sym : ∀ {a b}, adj a b → adj b a)
    (irr : ∀ a, ¬ adj a a)
    (free : NoSix adj) {r : ℝ} (hr : r^3 = (Fintype.card V : ℝ)) :
    (∑ x, ∑ y, Weighted.adjW adj x y) / 2 ≤
      0.598822 * Fintype.card V * r + 4800 * Fintype.card V := by
  cases isEmpty_or_nonempty V with
  | inl h => simp
  | inr h =>
    have pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hr' : 0 < r := by
      by_contra! hle
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hle, hr, pos]
    exact Weighted.hexagonBound (adj := adj) certificate ⟨sym, irr, free⟩ hr' hr

#print axioms certificate
#print axioms bound
end Hexagon

open Lean in
run_elab
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← collectAxioms ``Hexagon.bound do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
