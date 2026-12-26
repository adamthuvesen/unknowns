import four.Geometry
import four.Tight

namespace Petals.Four
open Finset

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {H : Finset V}
  {a b x : V} {e f g : Finset V}

/-- Two disjoint petals at ordinary points would leave a third at the high point. -/
private theorem petals_meet (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    (free : CrownFree E) (he : e ∈ E) (ae : a ∈ e) (be : b ∈ e) (xe : x ∈ e)
    (ax : a ≠ x) (bx : b ≠ x) (dx : 8 ≤ degree E x)
    (hf : f ∈ E) (af : a ∈ f) (hg : g ∈ E) (bg : b ∈ g) : ¬ Disjoint f g := by
  intro dis
  have fe : f ≠ e := fun eq => disjoint_left.mp dis.symm bg (eq.symm ▸ be)
  have ge : g ≠ e := fun eq => disjoint_left.mp dis af (eq.symm ▸ ae)
  have xf := lin.excludes he hf fe ae xe af ax
  have xg := lin.excludes he hg ge be xe bg bx
  have bound := card_union_le (f.erase a) (g.erase b)
  rw [card_erase_of_mem af,card_erase_of_mem bg,uniform f hf,uniform g hg] at bound
  obtain ⟨h,hh,xh,ne,d⟩ := lin.avoid (e := e) (S := f.erase a ∪ g.erase b) (x := x)
    (by simp [xf,xg]) (by omega)
  have ah := lin.excludes he hh ne xe ae xh ax.symm
  have bh := lin.excludes he hh ne xe be xh bx.symm
  obtain ⟨df,dg⟩ := disjoint_union_right.mp d
  refine free e he h hh f hf g hg ne fe ge (not_disjoint_iff.mpr ⟨x,xh,xe⟩)
    (not_disjoint_iff.mpr ⟨a,af,ae⟩) (not_disjoint_iff.mpr ⟨b,bg,be⟩) ?_ ?_ dis
  · exact disjoint_left.mpr fun y yh yf =>
      disjoint_left.mp df yh (mem_erase.mpr ⟨fun eq => ah (eq ▸ yh),yf⟩)
  · exact disjoint_left.mpr fun y yh yg =>
      disjoint_left.mp dg yh (mem_erase.mpr ⟨fun eq => bh (eq ▸ yh),yg⟩)

/-- The four lines through b meet any line through a at four distinct points. -/
private theorem closed_subset (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    (free : CrownFree E) (he : e ∈ E) (ae : a ∈ e) (be : b ∈ e) (xe : x ∈ e)
    (da : degree E a = 4) (db : degree E b = 4) (dx : 8 ≤ degree E x) :
    closed E a ⊆ closed E b := by
  intro y hy
  rcases mem_insert.mp hy with rfl | yn
  · exact subset_closed he be ae
  obtain ⟨_,f,hf,af,yf⟩ := mem_neighbors.mp yn
  by_cases bf : b ∈ f
  · exact subset_closed hf bf yf
  have ax : a ≠ x := by rintro rfl; omega
  have bx : b ≠ x := by rintro rfl; omega
  have all : (arms E b).filter (fun i => ¬ Disjoint i f) = arms E b := by
    refine filter_true_of_mem fun i hi => ?_
    obtain ⟨ih,bi⟩ := mem_filter.mp hi
    exact fun d => petals_meet uniform lin free he ae be xe ax bx dx hf af ih bi d.symm
  have size := support_card lin hf bf
  rw [all] at size
  change degree E b = _ at size
  have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := f) (s₂ := neighbors E b))
    (show f.card ≤ (f ∩ neighbors E b).card by rw [← size, db, uniform f hf])
  exact mem_insert_of_mem (inter_eq_left.mp eq yf)

private theorem closed_directions (lin : Linear E)
    (one : ∀ e ∈ E, (e ∩ H).card = 1) (ha : a ∉ H) :
    (closed E a ∩ H).card = degree E a := by
  have cut : closed E a ∩ H = neighbors E a ∩ H := by
    ext x
    simp only [closed,mem_inter,mem_insert]
    exact ⟨fun h => ⟨h.1.resolve_left (fun eq => ha (eq ▸ h.2)),h.2⟩,
      fun h => ⟨.inr h.1,h.2⟩⟩
  have pair : (arms E a : Set (Finset V)).PairwiseDisjoint (fun i => i.erase a ∩ H) := by
    intro i hi j hj ne
    exact (arm_pair lin a hi hj ne).mono inter_subset_left inter_subset_left
  rw [cut,neighbors,biUnion_inter,card_biUnion pair]
  calc
    _ = ∑ _e ∈ arms E a, 1 := by
      apply sum_congr rfl
      intro e he
      have eq : e.erase a ∩ H = e ∩ H := by
        ext x
        simp only [mem_inter,mem_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun eq => ha (eq ▸ h.2),h.1⟩,h.2⟩⟩
      rw [eq,one e (mem_filter.mp he).1]
    _ = _ := by simp [degree,arms]

/-- Equality holds exactly for assemblies of affine planes of order three with
shared direction points. The empty family on zero points uses zero planes. -/
theorem equality_iff [Fintype V] (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) :
    (CrownFree E ∧ 3 * E.card = 4 * (Fintype.card V - highCount E 4)) ↔
      ∃ H P, Assembly E H P := by
  constructor
  · rintro ⟨free,eq⟩
    obtain ⟨degrees,single⟩ := tight uniform lin free eq
    let H := univ.filter (fun x => 8 ≤ degree E x)
    let P := (univ \ H).image (closed E)
    have low {a : V} (ha : a ∉ H) : degree E a = 4 :=
      (degrees a).resolve_right (fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩))
    have one : ∀ e ∈ E, (e ∩ H).card = 1 := by
      intro e he
      have cut : e ∩ H = e.filter (fun x => 8 ≤ degree E x) := by
        ext x
        simp [H]
      rw [cut,single e he]
    have B : Blocks E H P := by
      refine ⟨one,?_,?_,?_,?_⟩
      · intro p hp
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
        have ah := (mem_sdiff.mp ha).2
        have cnt := card_sdiff_add_card_inter (closed E a) H
        rw [closed_directions lin one ah,closed_card uniform lin,low ah] at cnt
        omega
      · intro p hp
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
        have ah := (mem_sdiff.mp ha).2
        rw [closed_directions lin one ah,low ah]
      · intro a ha
        exact ⟨closed E a,mem_image.mpr ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩,rfl⟩,
          mem_insert_self _ _⟩
      · intro p hp b bp bh
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
        have ah := (mem_sdiff.mp ha).2
        rcases mem_insert.mp bp with rfl | bn
        · rfl
        obtain ⟨_,e,he,ae,be⟩ := mem_neighbors.mp bn
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ H).card by rw [one e he]; decide)
        obtain ⟨xe,xh⟩ := mem_inter.mp hx
        have dx := (mem_filter.mp xh).2
        exact Subset.antisymm
          (closed_subset uniform lin free he be ae xe (low bh) (low ah) dx)
          (closed_subset uniform lin free he ae be xe (low ah) (low bh) dx)
    refine ⟨H,P,B,?_⟩
    intro x hx
    have d := (mem_filter.mp hx).2
    rw [B.direction_degree uniform lin hx] at d
    omega
  · rintro ⟨H,P,A⟩
    exact ⟨A.crownFree uniform lin,A.equality uniform lin⟩

end Petals.Four

#print axioms Petals.Four.equality_iff
