import crown.Petals

namespace Petals.Quarter
open Finset

private def plane (i : Fin 80) := i.val / 20
private def direction (i : Fin 80) := i.val / 4 % 5

/-- Multiplication in the field with four elements, where 2 and 3 are the elements of order 3. -/
private def times (a b : ℕ) := if a = 0 ∨ b = 0 then 0 else 1 + (a + b - 2) % 3

/-- Each plane has 16 points. Points 64 through 68 represent directions. -/
private def line (i : Fin 80) : Finset (Fin 69) :=
  let a := direction i
  let b := i.val % 4
  let point (t : Fin 4) : Fin 69 :=
    let u := t.val
    let v := if a = 4 then 4*b + u else 4*u + (times a u ^^^ b) % 4
    ⟨16 * plane i + v, by dsimp only [v, b, u, plane]; split <;> omega⟩
  {point 0, point 1, point 2, point 3, ⟨64 + a, by unfold a direction; omega⟩}

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem meets : ∀ i j : Fin 80,
    (¬ Disjoint (line i) (line j)) ↔ plane i = plane j ∨ direction i = direction j := by
  decide +kernel

private theorem linearity : ∀ i j : Fin 80, i ≠ j → (line i ∩ line j).card ≤ 1 := by
  decide +kernel

/-- The coefficient 5/4 is attained: 80 sets on 69 points, five of them in at least ten sets. -/
theorem sharp : ∃ E : Finset (Finset (Fin 69)), (∀ e ∈ E, e.card = 5) ∧
    Linear E ∧ CrownFree E ∧ E.card = 80 ∧ highCount E 5 = 5 := by
  refine ⟨univ.image line, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact (show ∀ j, (line j).card = 5 by decide +kernel) i
  · intro e he f hf ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    obtain ⟨j, _, rfl⟩ := mem_image.mp hf
    exact linearity i j (fun h => ne (congrArg line h))
  · intro e he f hf g hg h hh _ _ _ a b c fg fh gh
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    obtain ⟨j, _, rfl⟩ := mem_image.mp hf
    obtain ⟨k, _, rfl⟩ := mem_image.mp hg
    obtain ⟨l, _, rfl⟩ := mem_image.mp hh
    rw [meets] at a b c
    have d := mt (meets j k).mpr (not_not.mpr fg)
    have p := mt (meets j l).mpr (not_not.mpr fh)
    have q := mt (meets k l).mpr (not_not.mpr gh)
    grind
  · decide +kernel
  · decide +kernel

end Petals.Quarter
#print axioms Petals.Quarter.sharp
