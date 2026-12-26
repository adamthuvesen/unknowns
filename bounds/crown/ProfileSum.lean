import crown.ProfileList

namespace Petals
open Finset
variable {V ι : Type*} [DecidableEq ι] {K B : ℕ}
    {U : Finset V} {C : Finset ι} {J : V → Finset ι} {near : ι → Finset ι}

/-- A constant cost per distinct label and a linear cost per point. -/
private theorem sum_profile_cost {p : V → ι} {f : V → ℝ} {a b : ℝ} {N : ℕ}
    (hb : 0 ≤ b) (count : (U.image p).card ≤ N)
    (bound : ∀ i ∈ U.image p, ∑ x ∈ U with p x = i, f x ≤
      ((U.filter (fun x => p x = i)).card : ℝ) * a + b) :
    ∑ x ∈ U, f x ≤ (U.card : ℝ) * a + b * N := by
  have maps : ∀ x ∈ U, p x ∈ U.image p := fun _ hx => mem_image_of_mem p hx
  have total := sum_fiberwise_of_maps_to maps (fun _ => a)
  simp only [sum_const, nsmul_eq_mul] at total
  rw [← sum_fiberwise_of_maps_to maps f]
  apply (sum_le_sum bound).trans
  rw [sum_add_distrib, total, sum_const, nsmul_eq_mul, mul_comm _ b]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) hb) _

variable [DecidableEq V] {A : ι → Finset (Finset V)} {r τ c ρ : ℝ}

/-- Sum the normalized degree energy over all points with nonempty local profiles.
The bin intervals may depend on the cluster as well as the label. -/
theorem degree_profile_sum (hr : 0 < r) (ht : 0 < τ) (hc : 0 < c)
    (bins : V → ι → Fin B)
    (active : ∀ x ∈ U, (J x).Nonempty)
    (sub : ∀ x ∈ U, J x ⊆ C)
    (locality : ∀ x ∈ U, ∀ i ∈ J x, J x ⊆ near i)
    (size : ∀ i ∈ C, (near i).card ≤ K)
    (disj : (C : Set ι).PairwiseDisjoint A)
    (lin : Linear (C.biUnion A))
    (cap : ∀ x ∈ U, (degree (C.biUnion A) x : ℝ) ≤ 2*r)
    (large : ∀ i ∈ C, c*r^2 ≤ ((A i).card : ℝ))
    (big : ∀ x ∈ U, ∀ i ∈ J x, τ*r ≤ (degree (A i) x : ℝ))
    (binning : ∀ i ∈ C, ∀ b : Fin B, ∃ L : ℝ, ∀ x ∈ U, i ∈ J x → bins x i = b →
      L ≤ (degree (A i) x : ℝ) ∧ (degree (A i) x : ℝ) ≤ L + ρ*r) :
    ∑ x ∈ U, ∑ i ∈ J x, (degree (A i) x : ℝ)^2 / (A i).card ≤
      U.card + 2*r*(C.card * 2^(K*B)) + 2*ρ^2*U.card/(τ*c) := by
  have count := degreeProfile_count bins active sub locality size
  refine (sum_profile_cost (a := 1 + 2*ρ^2/(τ*c)) (b := 2*r)
    (by positivity) count ?_).trans_eq ?_
  · intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    let W := U.filter fun x => degreeProfile J bins x = degreeProfile J bins y
    have same {x : V} (hx : x ∈ W) :
        J x = J y ∧ ∀ i ∈ J x, bins x i = bins y i :=
      degreeProfile_eq_iff.mp (mem_filter.mp hx).2
    have inc : (J y).biUnion A ⊆ C.biUnion A :=
      biUnion_subset_biUnion_of_subset_left A (sub y hy)
    have disj' : (J y : Set ι).PairwiseDisjoint A :=
      fun _ hi _ hj => disj (sub y hy hi) (sub y hy hj)
    have lin' : Linear ((J y).biUnion A) :=
      fun e he f hf => lin e (inc he) f (inc hf)
    have cap' : ∀ x ∈ W, (degree ((J y).biUnion A) x : ℝ) ≤ 2*r := by
      intro x hx
      apply le_trans _ (cap x (mem_filter.mp hx).1)
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ inc))
    have big' : ∀ x ∈ W, ∀ i ∈ J y, τ*r ≤ (degree (A i) x : ℝ) := by
      intro x hx
      rw [← (same hx).1]
      exact big x (mem_filter.mp hx).1
    have bins' : ∀ i ∈ J y, ∃ L : ℝ, ∀ x ∈ W,
        L ≤ (degree (A i) x : ℝ) ∧ (degree (A i) x : ℝ) ≤ L + ρ*r := by
      intro i hi
      obtain ⟨L,hL⟩ := binning i (sub y hy hi) (bins y i)
      refine ⟨L,fun x hx => ?_⟩
      have hix : i ∈ J x := (same hx).1.symm ▸ hi
      exact hL x (mem_filter.mp hx).1 hix ((same hx).2 i hix)
    have bound := degree_profile_class hr ht hc disj' lin' cap'
      (fun i hi => large i (sub y hy hi)) big' bins'
    refine le_trans (le_of_eq ?_) (bound.trans_eq ?_)
    · exact sum_congr rfl fun x hx => by rw [(same hx).1]
    · unfold W
      ring
  · push_cast
    ring

end Petals
