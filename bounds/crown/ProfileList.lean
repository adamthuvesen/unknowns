import crown.Profile
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

namespace Petals
open Finset
variable {V ι : Type*} [DecidableEq ι] {K B : ℕ}
    {U : Finset V} {C : Finset ι} {J : V → Finset ι} {bins : V → ι → Fin B}
    {near : ι → Finset ι}

/-- The list of active clusters, with one bin label at each active coordinate. -/
def degreeProfile (J : V → Finset ι) (bins : V → ι → Fin B) (x : V) :
    Finset (ι × Fin B) :=
  (J x).image fun i => (i, bins x i)

@[simp] theorem mem_degreeProfile {x : V} {i : ι} {b : Fin B} :
    (i,b) ∈ degreeProfile J bins x ↔ i ∈ J x ∧ bins x i = b := by
  simp [degreeProfile]

theorem degreeProfile_eq_iff {x y : V} :
    degreeProfile J bins x = degreeProfile J bins y ↔
      J x = J y ∧ ∀ i ∈ J x, bins x i = bins y i := by
  constructor
  · intro h
    have forward {i : ι} (hi : i ∈ J x) : i ∈ J y ∧ bins y i = bins x i := by
      apply mem_degreeProfile.mp
      rw [← h]
      exact mem_degreeProfile.mpr ⟨hi,rfl⟩
    refine ⟨Subset.antisymm (fun _ hi => (forward hi).1) ?_, fun _ hi => (forward hi).2.symm⟩
    intro i hi
    have hmem : (i,bins y i) ∈ degreeProfile J bins x := by
      rw [h]
      exact mem_degreeProfile.mpr ⟨hi,rfl⟩
    exact (mem_degreeProfile.mp hmem).1
  · rintro ⟨h, hb⟩
    unfold degreeProfile
    rw [← h]
    exact image_congr (fun i hi => by rw [hb i hi])

/-- Choose one active cluster as an anchor. Every pair in the profile belongs
to its local list times the label set, so that product's powerset covers it. -/
theorem degreeProfile_count (bins : V → ι → Fin B)
    (active : ∀ x ∈ U, (J x).Nonempty)
    (sub : ∀ x ∈ U, J x ⊆ C)
    (locality : ∀ x ∈ U, ∀ i ∈ J x, J x ⊆ near i)
    (size : ∀ i ∈ C, (near i).card ≤ K) :
    (U.image (degreeProfile J bins)).card ≤ C.card * 2^(K*B) := by
  let choices (i : ι) := (near i ×ˢ (univ : Finset (Fin B))).powerset
  have cover : U.image (degreeProfile J bins) ⊆ C.biUnion choices := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨i,hi⟩ := active x hx
    refine mem_biUnion.mpr ⟨i,sub x hx hi,mem_powerset.mpr ?_⟩
    apply image_subset_iff.mpr
    intro j hj
    exact mem_product.mpr ⟨locality x hx i hi hj,mem_univ _⟩
  apply ((card_le_card cover).trans card_biUnion_le).trans
  rw [← Nat.cast_id C.card, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  unfold choices
  rw [card_powerset, card_product, card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (size i hi))

end Petals
