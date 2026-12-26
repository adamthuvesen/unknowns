import crown.Petals

namespace Petals.Four
open Finset

private def plane (i : Fin 36) := i.val / 12
private def direction (i : Fin 36) := i.val / 3 % 4

/-- Each plane has nine points. Points 27 through 30 represent directions. -/
private def line (i : Fin 36) : Finset (Fin 31) :=
  let a := direction i
  let b := i.val % 3
  let point (t : Fin 3) : Fin 31 :=
    let u := t.val
    let v := if a = 3 then 3*b + u else 3*u + (a*u + b)%3
    ⟨9 * plane i + v, by dsimp only [v,b,u,plane]; split <;> omega⟩
  {point 0, point 1, point 2, ⟨27 + a, by unfold a direction; omega⟩}

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

private theorem meets : ∀ i j : Fin 36,
    (¬ Disjoint (line i) (line j)) ↔ plane i = plane j ∨ direction i = direction j := by
  decide +kernel

private theorem linearity : ∀ i j : Fin 36, i ≠ j → (line i ∩ line j).card ≤ 1 := by
  decide +kernel

/-- The coefficient 4/3 is attained. -/
theorem sharp : ∃ E : Finset (Finset (Fin 31)), (∀ e ∈ E, e.card = 4) ∧
    Linear E ∧ CrownFree E ∧ E.card = 36 ∧ highCount E 4 = 4 := by
  refine ⟨univ.image line, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact (show ∀ j, (line j).card = 4 by decide +kernel) i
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

end Petals.Four
#print axioms Petals.Four.sharp
