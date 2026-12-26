import four.Definitions

namespace Petals.Four
open Finset

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y z : V}
    {i j f g : Finset V}

private theorem own_yard (hi : i ∈ arms E x) (hy : y ∈ i.erase x) :
    y ∈ neighbors E x := mem_biUnion.mpr ⟨i,hi,hy⟩

/-- Two disjoint petals must cover all the spokes, with the base counted twice. -/
private theorem retained_pair (uniform : ∀ e ∈ E, e.card = 4)
    (lin : Linear E) (free : CrownFree E) (hi : i ∈ arms E x)
    (hy : y ∈ i.erase x) (hz : z ∈ i.erase x)
    (hf : f ∈ E) (fy : y ∈ f) (fi : f ≠ i)
    (hg : g ∈ E) (gz : z ∈ g) (gi : g ≠ i) (fg : Disjoint f g) :
    f ∈ kept E x := by
  obtain ⟨ei,xi⟩ := mem_filter.mp hi
  obtain ⟨yx,yi⟩ := mem_erase.mp hy
  obtain ⟨zx,zi⟩ := mem_erase.mp hz
  have xf := lin.excludes ei hf fi yi xi fy yx
  have xg := lin.excludes ei hg gi zi xi gz zx
  refine mem_filter.mpr ⟨hf,xf,?_⟩
  let S := f ∩ neighbors E x
  have ys : y ∈ S := mem_inter.mpr ⟨fy,own_yard hi hy⟩
  have pos := card_pos.mpr (show S.Nonempty from ⟨y,ys⟩)
  change degree E x ≤ S.card + 3
  by_contra miss
  have bound := card_union_le (S.erase y) (g.erase z)
  rw [card_erase_of_mem ys,card_erase_of_mem gz,uniform g hg] at bound
  obtain ⟨h,hh,xh,ne,d⟩ := lin.avoid (e := i) (S := S.erase y ∪ g.erase z)
    (x := x) (by simp [S,xf,xg]) (by omega)
  obtain ⟨dl,dr⟩ := disjoint_union_right.mp d
  have yh := lin.excludes ei hh ne xi yi xh yx.symm
  have zh := lin.excludes ei hh ne xi zi xh zx.symm
  have dhf : Disjoint h f := by
    refine disjoint_left.mpr fun w wh wf => disjoint_left.mp dl wh ?_
    have hw : w ∈ h.erase x := mem_erase.mpr ⟨fun eq => xf (eq ▸ wf),wh⟩
    exact mem_erase.mpr ⟨fun eq => yh (eq ▸ wh),mem_inter.mpr
      ⟨wf,own_yard (mem_filter.mpr ⟨hh,xh⟩ : h ∈ arms E x) hw⟩⟩
  have dhg : Disjoint h g := by
    refine disjoint_left.mpr fun w wh wg => disjoint_left.mp dr wh ?_
    exact mem_erase.mpr ⟨fun eq => zh (eq ▸ wh),wg⟩
  exact free i ei h hh f hf g hg ne fi gi
    (not_disjoint_iff.mpr ⟨x,xh,xi⟩) (not_disjoint_iff.mpr ⟨y,fy,yi⟩)
    (not_disjoint_iff.mpr ⟨z,gz,zi⟩) dhf dhg fg

private theorem retained_high (uniform : ∀ e ∈ E, e.card = 4)
    (lin : Linear E) (free : CrownFree E) (hi : i ∈ arms E x)
    (hy : y ∈ i.erase x) (hz : z ∈ i.erase x) (yz : y ≠ z)
    (high : 5 ≤ degree E z) (hf : f ∈ E) (fy : y ∈ f) (fi : f ≠ i) :
    f ∈ kept E x := by
  have ei := (mem_filter.mp hi).1
  have yi := mem_of_mem_erase hy
  have zi := mem_of_mem_erase hz
  have zf := lin.excludes ei hf fi yi zi fy yz
  obtain ⟨g,hg,gz,gi,d⟩ := lin.avoid (e := i) (S := f.erase y)
    (x := z) (fun h => zf (mem_of_mem_erase h))
    (by rw [card_erase_of_mem fy,uniform f hf]; omega)
  have yg := lin.excludes ei hg gi zi yi gz yz.symm
  apply retained_pair uniform lin free hi hy hz hf fy fi hg gz gi
  exact disjoint_left.mpr fun w wf wg =>
    disjoint_left.mp d wg (mem_erase.mpr ⟨fun eq => yg (eq ▸ wg),wf⟩)

private theorem inject_points {F : Finset (Finset V)} {U : Finset V}
    (lin : Linear E) (through : ∀ f ∈ F, f ∈ E ∧ y ∈ f)
    (out : y ∉ U) (meet : ∀ f ∈ F, ¬Disjoint f U) : F.card ≤ U.card := by
  let : Nonempty V := ⟨y⟩
  choose! point pf pu using (fun f hf => not_disjoint_iff.mp (meet f hf))
  refine card_le_card_of_injOn point pu ?_
  intro f hf g hg e
  obtain ⟨ef,yf⟩ := through f hf
  obtain ⟨eg,yg⟩ := through g hg
  by_contra ne
  exact lin.excludes ef eg (Ne.symm ne) yf (pf f hf) yg
    (fun h => out (h.symm ▸ pu f hf)) (e.symm ▸ pf g hg)

private theorem local_subset (hi : i ∈ arms E x) (y : V) :
    arms (kept E x) y ⊆ (arms E y).erase i := by
  intro f hf
  obtain ⟨kf,yf⟩ := mem_filter.mp hf
  obtain ⟨ef,xf,_⟩ := mem_filter.mp kf
  exact mem_erase.mpr ⟨fun e => xf (e.symm ▸ (mem_filter.mp hi).2),mem_filter.mpr ⟨ef,yf⟩⟩

/-- All lines off the spoke survive when another point has degree at least five. -/
theorem retained_degree (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) (free : CrownFree E)
    (_dx : degree E x = 6 ∨ degree E x = 7) {i : Finset V} (hi : i ∈ arms E x)
    {y z : V} (hy : y ∈ i.erase x) (hz : z ∈ i.erase x) (ne : y ≠ z)
    (dz : 5 ≤ degree E z) : t E x y = degree E y - 1 := by
  have iy : i ∈ arms E y := mem_filter.mpr ⟨(mem_filter.mp hi).1,mem_of_mem_erase hy⟩
  have eq : arms (kept E x) y = (arms E y).erase i := by
    refine Subset.antisymm (local_subset hi y) ?_
    intro f hf
    obtain ⟨fi,fy⟩ := mem_erase.mp hf
    obtain ⟨ef,yf⟩ := mem_filter.mp fy
    exact mem_filter.mpr ⟨retained_high uniform lin free hi hy hz ne dz ef yf fi,yf⟩
  change (arms (kept E x) y).card = (arms E y).card - 1
  rw [eq,card_erase_of_mem iy]

/-- A line through the other high point avoiding j witnesses all the
intersections counted here. Its three remaining points suffice. -/
theorem capped (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) (free : CrownFree E)
    (_dx : degree E x = 6 ∨ degree E x = 7) {i : Finset V} (hi : i ∈ arms E x)
    {y z : V} (hy : y ∈ i.erase x) (hz : z ∈ i.erase x) (ne : y ≠ z)
    (dz : 5 ≤ degree E z) (_other : ∃ w ∈ i.erase x, w ≠ z ∧ 5 ≤ degree E w)
    {j : Finset V} (hj : j ∈ arms E x) (ji : j ≠ i) : p E x y j ≤ 3 := by
  obtain ⟨ei,xi⟩ := mem_filter.mp hi
  obtain ⟨ej,xj⟩ := mem_filter.mp hj
  obtain ⟨_,yi⟩ := mem_erase.mp hy
  obtain ⟨zx,zi⟩ := mem_erase.mp hz
  have zj := lin.excludes ei ej ji xi zi xj zx.symm
  obtain ⟨g,eg,zg,gi,d⟩ := lin.avoid (e := i) (x := z) (S := j.erase x)
    (fun h => zj (mem_of_mem_erase h))
    (by rw [card_erase_of_mem xj,uniform j ej]; omega)
  have xg := lin.excludes ei eg gi zi xi zg zx
  have yg := lin.excludes ei eg gi zi yi zg ne.symm
  have gj : Disjoint g j := disjoint_left.mpr fun w wg wj =>
    disjoint_left.mp d wg (mem_erase.mpr ⟨fun eq => xg (eq ▸ wg),wj⟩)
  let F := arms (avoiding E x j) y
  have facts : ∀ f ∈ F, f ∈ E ∧ y ∈ f ∧ f ≠ i ∧ Disjoint j f := by
    intro f hf
    obtain ⟨af,yf⟩ := mem_filter.mp hf
    obtain ⟨kf,jf⟩ := mem_filter.mp af
    obtain ⟨ef,xf,_⟩ := mem_filter.mp kf
    exact ⟨ef,yf,fun eq => xf (eq.symm ▸ xi),jf⟩
  have size : (g.erase z).card = 3 := by rw [card_erase_of_mem zg,uniform g eg]
  change F.card ≤ 3
  rw [← size]
  apply inject_points (y := y) lin (fun f hf => ⟨(facts f hf).1,(facts f hf).2.1⟩)
    (fun h => yg (mem_of_mem_erase h))
  intro f hf miss
  obtain ⟨ef,yf,fi,jf⟩ := facts f hf
  have zf := lin.excludes ei ef fi yi zi yf ne
  have fg : Disjoint f g := disjoint_left.mpr fun w wf wg =>
    disjoint_left.mp miss wf (mem_erase.mpr ⟨fun eq => zf (eq ▸ wf),wg⟩)
  exact free i ei j ej f ef g eg ji fi gi
    (not_disjoint_iff.mpr ⟨x,xj,xi⟩) (not_disjoint_iff.mpr ⟨y,yf,yi⟩)
    (not_disjoint_iff.mpr ⟨z,zg,zi⟩) jf gj.symm fg

/-- Three lines at z account for all points of a discarded line other than y. -/
private theorem covered_elsewhere (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    (free : CrownFree E) (hi : i ∈ arms E x) (hy : y ∈ i.erase x) (hz : z ∈ i.erase x)
    (ne : y ≠ z) (dz : degree E z = 4)
    (ef : f ∈ E) (yf : y ∈ f) (fi : f ≠ i) (miss : f ∉ kept E x) :
    f.erase y ⊆ ((arms E z).erase i).biUnion id := by
  let Z := (arms E z).erase i
  have ei := (mem_filter.mp hi).1
  have yi := mem_of_mem_erase hy
  have zi := mem_of_mem_erase hz
  have zf := lin.excludes ei ef fi yi zi yf ne
  have iz : i ∈ arms E z := mem_filter.mpr ⟨ei,zi⟩
  have count : (f.erase y).card = Z.card := by
    change (arms E z).card = 4 at dz
    rw [card_erase_of_mem yf,uniform f ef]
    unfold Z
    rw [card_erase_of_mem iz,dz]
  let U := (f.erase y) ∩ Z.biUnion id
  have eq : U = f.erase y := by
    refine eq_of_subset_of_card_le inter_subset_left ?_
    rw [count]
    apply inject_points (y := z) lin (fun g hg => mem_filter.mp (mem_erase.mp hg).2)
      (fun h => zf (mem_of_mem_erase (mem_inter.mp h).1))
    intro g hg
    obtain ⟨gi,hzg⟩ := mem_erase.mp hg
    obtain ⟨eg,zg⟩ := mem_filter.mp hzg
    have yg := lin.excludes ei eg gi zi yi zg ne.symm
    have cross : ¬ Disjoint f g :=
      fun dis => miss (retained_pair uniform lin free hi hy hz ef yf fi eg zg gi dis)
    obtain ⟨w,wf,wg⟩ := not_disjoint_iff.mp cross
    exact not_disjoint_iff.mpr ⟨w,wg,mem_inter.mpr
      ⟨mem_erase.mpr ⟨fun h => yg (h ▸ wg),wf⟩,mem_biUnion.mpr ⟨g,hg,wg⟩⟩⟩
  exact fun _ h => (mem_inter.mp (show _ ∈ U from eq.symm ▸ h)).2

/-- Each discarded line spends at least 8−D outside points. The three
retained lines through z can supply at most 3(7−D) such points in total. -/
theorem few_dropped (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) (free : CrownFree E)
    (dx : degree E x = 6 ∨ degree E x = 7) {i : Finset V} (hi : i ∈ arms E x)
    {y z : V} (hy : y ∈ i.erase x) (hz : z ∈ i.erase x) (ne : y ≠ z)
    (dy : 5 ≤ degree E y) (dz : degree E z = 4) :
    degree E y - 1 ≤ t E x y + (7 - degree E x) := by
  let Z := (arms E z).erase i
  let R := (arms E y).erase i \ arms (kept E x) y
  let outside := fun f : Finset V => f \ neighbors E x
  obtain ⟨ei,xi⟩ := mem_filter.mp hi
  obtain ⟨yx,yi⟩ := mem_erase.mp hy
  have iy : i ∈ arms E y := mem_filter.mpr ⟨ei,yi⟩
  have iz : i ∈ arms E z := mem_filter.mpr ⟨ei,mem_of_mem_erase hz⟩
  have yyard := own_yard hi hy
  have zsize : Z.card = 3 := by
    unfold Z
    change (arms E z).card = 4 at dz
    rw [card_erase_of_mem iz,dz]
  have rsize : R.card + t E x y = degree E y - 1 := by
    have h := card_sdiff_add_card_eq_card (local_subset hi y)
    rw [card_erase_of_mem iy] at h
    exact h
  have facts : ∀ f ∈ R, f ∈ E ∧ y ∈ f ∧ f ≠ i ∧ f ∉ kept E x := by
    intro f hf
    obtain ⟨m,notm⟩ := mem_sdiff.mp hf
    obtain ⟨fi,m⟩ := mem_erase.mp m
    obtain ⟨ef,yf⟩ := mem_filter.mp m
    exact ⟨ef,yf,fi,fun k => notm (mem_filter.mpr ⟨k,yf⟩)⟩
  have lower : R.card * (8 - degree E x) ≤ (R.biUnion outside).card := by
    have dis : (R : Set (Finset V)).PairwiseDisjoint outside := by
      intro f hf g hg n
      obtain ⟨ef,yf,_⟩ := facts f hf
      obtain ⟨eg,yg,_⟩ := facts g hg
      refine disjoint_left.mpr fun w wf wg => ?_
      obtain ⟨wf,ny⟩ := mem_sdiff.mp wf
      exact lin.excludes ef eg n.symm yf wf yg (fun eq => ny (eq ▸ yyard)) (mem_sdiff.mp wg).1
    rw [card_biUnion dis, ← Nat.cast_id R.card, ← nsmul_eq_mul]
    apply card_nsmul_le_sum
    intro f hf
    obtain ⟨ef,yf,fi,k⟩ := facts f hf
    have xf := lin.excludes ei ef fi yi xi yf yx
    have lt : (f ∩ neighbors E x).card + 3 < degree E x :=
      lt_of_not_ge fun h => k (mem_filter.mpr ⟨ef,xf,h⟩)
    have h := card_sdiff_add_card_inter f (neighbors E x)
    rw [uniform f ef] at h
    unfold outside
    omega
  have sub : R.biUnion outside ⊆ Z.biUnion outside := by
    intro w hw
    obtain ⟨f,hf,wf⟩ := mem_biUnion.mp hw
    obtain ⟨ef,yf,fi,k⟩ := facts f hf
    obtain ⟨wf,ny⟩ := mem_sdiff.mp wf
    have wy : w ∈ f.erase y := mem_erase.mpr ⟨fun eq => ny (eq.symm ▸ yyard),wf⟩
    obtain ⟨g,hg,wg⟩ := mem_biUnion.mp (covered_elsewhere uniform lin free hi hy hz ne dz ef yf fi k wy)
    exact mem_biUnion.mpr ⟨g,hg,mem_sdiff.mpr ⟨wg,ny⟩⟩
  have upper : (Z.biUnion outside).card ≤ Z.card * (7 - degree E x) := by
    apply card_biUnion_le.trans
    rw [← Nat.cast_id Z.card, ← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro g hg
    obtain ⟨gi,m⟩ := mem_erase.mp hg
    obtain ⟨eg,zg⟩ := mem_filter.mp m
    have k := retained_high uniform lin free hi hz hy ne.symm dy eg zg gi
    have bound := (mem_filter.mp k).2.2
    have h := card_sdiff_add_card_inter g (neighbors E x)
    rw [uniform g eg] at h
    unfold outside
    omega
  have done := lower.trans ((card_le_card sub).trans upper)
  rw [zsize] at done
  rcases dx with h|h <;> rw [h] at done ⊢ <;> omega
end Petals.Four
