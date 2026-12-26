import four.Definitions

namespace Petals.Four
open Finset

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x : V}

theorem arm_pair (lin : Linear E) (x : V) :
    (arms E x : Set (Finset V)).PairwiseDisjoint (fun i => i.erase x) := by
  intro i hi j hj ne
  obtain ⟨ie,xi⟩ := mem_filter.mp hi
  obtain ⟨je,xj⟩ := mem_filter.mp hj
  refine disjoint_left.mpr fun y hy jy => ?_
  obtain ⟨yx,yi⟩ := mem_erase.mp hy
  exact lin.excludes ie je ne.symm xi yi xj yx.symm (mem_of_mem_erase jy)

theorem support_card (lin : Linear E) {f : Finset V} (hf : f ∈ E) (hx : x ∉ f) :
    ((arms E x).filter (fun i => ¬ Disjoint i f)).card = (f ∩ neighbors E x).card := by
  have pair : (arms E x : Set (Finset V)).PairwiseDisjoint (fun i => f ∩ i.erase x) := by
    intro i hi j hj ne
    exact (arm_pair lin x hi hj ne).mono inter_subset_right inter_subset_right
  unfold neighbors
  rw [inter_biUnion,card_biUnion pair, ← Nat.cast_id ((arms E x).filter _).card, ← sum_boole]
  apply sum_congr rfl
  intro i hi
  obtain ⟨ie,xi⟩ := mem_filter.mp hi
  have eq : f ∩ i.erase x = i ∩ f := by
    ext y
    simp only [mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.2.2,h.1⟩,fun h => ⟨h.2,fun e => hx (e ▸ h.2),h.1⟩⟩
  rw [eq]
  split
  · rename_i h
    have le := lin i ie f hf (fun e => hx (e ▸ xi))
    exact Nat.le_antisymm (Nat.pos_of_ne_zero
      (fun z => h (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z)))) le
  · rename_i h
    rw [disjoint_iff_inter_eq_empty.mp (not_not.mp h),card_empty]

theorem sum_p (lin : Linear E) (x y : V) :
    (∑ i ∈ arms E x, p E x y i) + (∑ f ∈ (kept E x).filter (y ∈ ·), (f ∩ neighbors E x).card) =
      degree E x * t E x y := by
  let K := (kept E x).filter (y ∈ ·)
  have sw (i : Finset V) : p E x y i = ∑ f ∈ K, if Disjoint i f then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    unfold p degree avoiding K
    simp [filter_filter,and_comm]
  simp_rw [sw]
  rw [sum_comm]
  simp only [sum_boole,Nat.cast_id]
  rw [← sum_add_distrib, Nat.mul_comm, ← Nat.cast_id (t E x y), ← nsmul_eq_mul]
  change _ = K.card • (arms E x).card
  rw [← sum_const]
  apply sum_congr rfl
  intro f hf
  obtain ⟨he,hx,_⟩ := mem_filter.mp (mem_filter.mp hf).1
  rw [← support_card lin he hx]
  exact card_filter_add_card_filter_not _

theorem avoiding_inter (_uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    (free : CrownFree E) (dx : degree E x = 6 ∨ degree E x = 7)
    {i : Finset V} (hi : i ∈ arms E x) :
    ∀ f ∈ avoiding E x i, ∀ g ∈ avoiding E x i, ¬Disjoint f g := by
  intro f hf g hg dis
  let L (a : Finset V) := (arms E x).filter (fun j => ¬ Disjoint j a)
  have size (a : Finset V) (ha : a ∈ avoiding E x i) :
      degree E x ≤ (L a).card + 3 ∧ L a ⊆ (arms E x).erase i := by
    obtain ⟨hk,di⟩ := mem_filter.mp ha
    obtain ⟨he,hx,hs⟩ := mem_filter.mp hk
    unfold L
    rw [support_card lin he hx]
    refine ⟨hs,fun j hj => ?_⟩
    obtain ⟨h,n⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨fun eq => n (eq.symm ▸ di),h⟩
  obtain ⟨a,u⟩ := size f hf
  obtain ⟨b,v⟩ := size g hg
  have sm := card_le_card (union_subset u v)
  rw [card_erase_of_mem hi] at sm
  change _ ≤ degree E x - 1 at sm
  have eq := card_union_add_card_inter (L f) (L g)
  obtain ⟨j,jm⟩ := card_pos.mp (show 0 < (L f ∩ L g).card by omega)
  obtain ⟨jf,jg⟩ := mem_inter.mp jm
  obtain ⟨je,xj⟩ := mem_filter.mp (mem_filter.mp jf).1
  obtain ⟨ie,xi⟩ := mem_filter.mp hi
  obtain ⟨kf,df⟩ := mem_filter.mp hf
  obtain ⟨kg,dg⟩ := mem_filter.mp hg
  obtain ⟨fe,xf,_⟩ := mem_filter.mp kf
  obtain ⟨ge,xg,_⟩ := mem_filter.mp kg
  exact free j je i ie f fe g ge (ne_of_mem_erase (u jf)).symm
    (fun h => xf (h.symm ▸ xj)) (fun h => xg (h.symm ▸ xj))
    (not_disjoint_iff.mpr ⟨x,xi,xj⟩) (fun d => (mem_filter.mp jf).2 d.symm)
    (fun d => (mem_filter.mp jg).2 d.symm) df dg dis
end Petals.Four

namespace Petals.Four
open Finset

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x : V}

theorem arm_hits (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    {y : V} {i : Finset V} (hi : i ∈ arms E x) (out : y ∉ i.erase x) :
    p E x y i ≤ t E x y ∧ t E x y ≤ p E x y i + 3 := by
  let S := (kept E x).filter (y ∈ ·)
  let A := S.filter fun h => ¬ Disjoint i h
  have eq : p E x y i = (S.filter (Disjoint i)).card := by
    unfold p degree avoiding S
    simp only [filter_filter]
    congr 1
    ext
    simp [and_comm]
  have facts {h : Finset V} (hh : h ∈ A) : h ∈ E ∧ y ∈ h ∧ x ∉ h ∧ ¬ Disjoint i h := by
    obtain ⟨hs,d⟩ := mem_filter.mp hh
    obtain ⟨hk,hy⟩ := mem_filter.mp hs
    obtain ⟨he,hx,_⟩ := mem_filter.mp hk
    exact ⟨he,hy,hx,d⟩
  have atMost : A.card ≤ 3 := by
    have pair : (A : Set (Finset V)).PairwiseDisjoint (fun h => h ∩ i) := by
      intro h hh k hk ne
      obtain ⟨he,hy,hx,_⟩ := facts hh
      obtain ⟨ke,ky,_⟩ := facts hk
      refine disjoint_left.mpr fun z zh zk => ?_
      obtain ⟨zmem,zi⟩ := mem_inter.mp zh
      have zx : z ≠ x := fun e => hx (e ▸ zmem)
      have yz : y ≠ z := fun e =>
        out (e.symm ▸ mem_erase.mpr ⟨zx,zi⟩)
      exact lin.excludes he ke ne.symm hy zmem ky yz (mem_inter.mp zk).1
    calc
      _ = ∑ _h ∈ A, (1:ℕ) := by simp
      _ ≤ ∑ h ∈ A, (h ∩ i).card := by
        apply sum_le_sum
        intro h hh
        obtain ⟨z,zi,zh⟩ := not_disjoint_iff.mp (facts hh).2.2.2
        exact card_pos.mpr ⟨z,mem_inter.mpr ⟨zh,zi⟩⟩
      _ ≤ (i.erase x).card := by
        rw [← card_biUnion pair]
        apply card_le_card
        intro z hz
        obtain ⟨h,hh,mem⟩ := mem_biUnion.mp hz
        obtain ⟨zh,zi⟩ := mem_inter.mp mem
        exact mem_erase.mpr ⟨fun e => (facts hh).2.2.1 (e ▸ zh),zi⟩
      _ = 3 := by
        obtain ⟨he,hx⟩ := mem_filter.mp hi
        rw [card_erase_of_mem hx, uniform i he]
  have count : (S.filter (Disjoint i)).card + A.card = S.card :=
    card_filter_add_card_filter_not _
  rw [eq]
  change _ ≤ S.card ∧ S.card ≤ _
  omega

end Petals.Four
