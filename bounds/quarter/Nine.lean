import four.Support
import quarter.Twelve

namespace Petals.Quarter
open Finset Four

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x : V}

/-- The arms met by a set. -/
private def met (E : Finset (Finset V)) (x : V) (f : Finset V) : Finset (arms E x) :=
  univ.filter fun j => ¬ Disjoint f j.1

private theorem mem_met {f : Finset V} {j : arms E x} : j ∈ met E x f ↔ ∃ y ∈ f, y ∈ j.1 := by
  rw [met, mem_filter]; simp only [mem_univ, true_and, not_disjoint_iff]

private theorem arm_mem (j : arms E x) : j.1 ∈ E ∧ x ∈ j.1 := mem_filter.mp j.2

private theorem mem_neighbors {y : V} : y ∈ neighbors E x ↔ ∃ j : arms E x, y ∈ j.1 ∧ y ≠ x := by
  simp only [neighbors, mem_biUnion, mem_erase, Subtype.exists, exists_prop]
  exact ⟨fun ⟨j, hj, ne, hy⟩ => ⟨j, hj, hy, ne⟩, fun ⟨j, hj, hy, ne⟩ => ⟨j, hj, ne, hy⟩⟩

/-- Two disjoint sets that meet a common arm meet all arms. -/
private theorem cover (free : CrownFree E) {f g : Finset V} (hf : f ∈ E)
    (hg : g ∈ E) (xf : x ∉ f) (xg : x ∉ g) (dis : Disjoint f g) {l : arms E x}
    (lf : l ∈ met E x f) (lg : l ∈ met E x g) : met E x f ∪ met E x g = univ := by
  refine eq_univ_iff_forall.mpr fun j => ?_
  by_contra h
  simp only [mem_union, met, mem_filter, mem_univ, true_and, not_or, not_not] at h lf lg
  have ne : j.1 ≠ l.1 := fun e => lf (e ▸ h.1)
  exact free l.1 (arm_mem l).1 j.1 (arm_mem j).1 f hf g hg ne
    (fun e => xf (e ▸ (arm_mem l).2)) (fun e => xg (e ▸ (arm_mem l).2))
    (not_disjoint_iff.mpr ⟨x, (arm_mem j).2, (arm_mem l).2⟩) lf lg h.1.symm h.2.symm dis

/-- A point in nine sets has at most twelve neighbors in six or more sets. -/
theorem nine (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E)
    (dx : degree E x = 9) :
    ((neighbors E x).filter (6 ≤ degree E ·)).card ≤ 12 := by
  classical
  have size : Fintype.card (arms E x) = 9 := by rw [Fintype.card_coe]; exact dx
  have : Nonempty (arms E x) := Fintype.card_pos_iff.mp (by omega)
  let ln : V → arms E x := fun y =>
    if h : ∃ j : arms E x, y ∈ j.1 ∧ y ≠ x then h.choose else Classical.arbitrary _
  have on {y : V} (hy : y ∈ neighbors E x) : y ∈ (ln y).1 ∧ y ≠ x := by
    have h := mem_neighbors.mp hy
    simp only [ln, dite_eq_left h]; exact h.choose_spec
  have line {y : V} {j : arms E x} (hj : y ∈ j.1) (ne : y ≠ x) :
      y ∈ neighbors E x ∧ ln y = j := by
    have hy := mem_neighbors.mpr ⟨j, hj, ne⟩
    refine ⟨hy, by_contra fun h => ?_⟩
    exact lin.excludes (arm_mem j).1 (arm_mem (ln y)).1 (fun e => h (Subtype.ext e)) (arm_mem j).2 hj
      (arm_mem (ln y)).2 ne.symm (on hy).1
  have image {f : Finset V} (xf : x ∉ f) : (f ∩ neighbors E x).image ln = met E x f := by
    ext j
    rw [mem_met, mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, (mem_inter.mp hy).1, (on (mem_inter.mp hy).2).1⟩
    · rintro ⟨y, hy, hj⟩
      have := line hj fun e => xf (e ▸ hy)
      exact ⟨y, mem_inter.mpr ⟨hy, this.1⟩, this.2⟩
  have most {f : Finset V} (hf : f ∈ E) (xf : x ∉ f) : (met E x f).card ≤ 5 := by
    rw [← image xf, ← uniform f hf]
    exact card_image_le.trans (card_le_card inter_subset_left)
  have full {f : Finset V} (hf : f ∈ E) (xf : x ∉ f) (h : 5 ≤ (met E x f).card) :
      f ⊆ neighbors E x := by
    rw [← image xf] at h
    have := h.trans card_image_le
    rw [← uniform f hf] at this
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left this)
  let F := E.filter fun f => x ∉ f ∧ f ⊆ neighbors E x ∧ (met E x f).card = 5
  have type {f : Finset V} (hf : f ∈ F) : f.image ln = met E x f := by
    obtain ⟨_, xf, sub, _⟩ := mem_filter.mp hf
    rw [← image xf, inter_eq_left.mpr sub]
  -- a set through q off a given set that meets the arm of q elsewhere
  have away {f : Finset V} (hf : f ∈ E) (xf : x ∉ f) {q : V} (hq : q ∈ neighbors E x)
      (dq : 6 ≤ degree E q) (off : q ∉ f) (hit : ln q ∈ met E x f) :
      ∃ g ∈ E, q ∈ g ∧ x ∉ g ∧ met E x f ∪ met E x g = univ ∧ ln q ∈ met E x g := by
    obtain ⟨p, pf, pl⟩ := mem_met.mp hit
    obtain ⟨ql, qx⟩ := on hq
    obtain ⟨g, hg, qg, gl, dis⟩ := lin.avoid (e := (ln q).1) (S := f.erase p) (x := q)
      (fun h => off (mem_of_mem_erase h)) (by rw [card_erase_of_mem pf, uniform f hf]; omega)
    have xg := lin.excludes (arm_mem (ln q)).1 hg gl ql (arm_mem (ln q)).2 qg qx
    have pg := lin.excludes (arm_mem (ln q)).1 hg gl ql pl qg fun e => off (e ▸ pf)
    have dis' : Disjoint f g := disjoint_left.mpr fun y yf yg =>
      disjoint_left.mp dis yg (mem_erase.mpr ⟨fun e => pg (e ▸ yg), yf⟩)
    have lg : ln q ∈ met E x g := mem_met.mpr ⟨q, qg, ql⟩
    exact ⟨g, hg, qg, xg, cover free hf hg xf xg dis' hit lg, lg⟩
  have share {f g : Finset V} {l : arms E x} (hu : met E x f ∪ met E x g = univ)
      (lf : l ∈ met E x f) (lg : l ∈ met E x g) :
      10 ≤ (met E x f).card + (met E x g).card := by
    have h := card_union_add_card_inter (met E x f) (met E x g)
    rw [hu, card_univ, size] at h
    have : 0 < (met E x f ∩ met E x g).card := card_pos.mpr ⟨l, mem_inter.mpr ⟨lf, lg⟩⟩
    omega
  refine Frame.twelve (N := neighbors E x) (F := F) (ln := ln) ⟨size, filter_subset _ _, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    have c : (l.1.erase x).card = 4 := by
      rw [card_erase_of_mem (arm_mem l).2, uniform _ (arm_mem l).1]
    rw [← c]
    refine card_le_card fun y hy => ?_
    obtain ⟨hy, e⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨(on hy).2, e ▸ (on hy).1⟩
  · exact fun f hf => (mem_filter.mp hf).2.2.1
  · exact fun f hf => uniform f (mem_filter.mp hf).1
  · exact fun f hf => (type hf).symm ▸ (mem_filter.mp hf).2.2.2
  · intro f hf g hg y z yf zf yg zg ne
    by_contra h
    exact lin.excludes (mem_filter.mp hf).1 (mem_filter.mp hg).1 (Ne.symm h) yf zf yg ne zg
  · intro f hf g hg l lf lg big
    rw [type hf] at lf big
    rw [type hg] at lg big
    obtain ⟨ef, xf, _⟩ := mem_filter.mp hf
    obtain ⟨eg, xg, _⟩ := mem_filter.mp hg
    by_contra! no
    exact big (cover free ef eg xf xg (disjoint_left.mpr no) lf lg)
  · intro f hf q hq off hit
    obtain ⟨ef, xf, _, five⟩ := mem_filter.mp hf
    obtain ⟨hq, dq⟩ := mem_filter.mp hq
    rw [type hf] at hit ⊢
    obtain ⟨g, eg, qg, xg, hu, lg⟩ := away ef xf hq dq off hit
    have ten := share hu hit lg
    have mg := most eg xg
    have gF : g ∈ F := mem_filter.mpr ⟨eg, xg, full eg xg (by omega), by omega⟩
    refine ⟨g, gF, qg, ?_⟩
    rw [type gF]
    refine (eq_of_subset_of_card_le (insert_subset lg fun j hj => ?_) ?_).symm
    · have : j ∈ met E x f ∪ met E x g := hu ▸ mem_univ j
      exact (mem_union.mp this).resolve_left (mem_compl.mp hj)
    · rw [card_insert_of_notMem (by simpa using hit), card_compl, size]; omega
  · intro q hq q' hq' ne same
    obtain ⟨hq, dq⟩ := mem_filter.mp hq
    obtain ⟨hq', dq'⟩ := mem_filter.mp hq'
    obtain ⟨ql, qx⟩ := on hq
    have sub : (E.filter (q ∈ ·)).erase (ln q).1 ⊆ F.filter (q ∈ ·) := by
      intro g hg
      obtain ⟨gl, hg⟩ := mem_erase.mp hg
      obtain ⟨hg, qg⟩ := mem_filter.mp hg
      have xg := lin.excludes (arm_mem (ln q)).1 hg gl ql (arm_mem (ln q)).2 qg qx
      have off := lin.excludes (arm_mem (ln q)).1 hg gl ql (same ▸ (on hq').1) qg ne
      have lg : ln q ∈ met E x g := mem_met.mpr ⟨q, qg, ql⟩
      obtain ⟨f, hf, _, xf, hu, lf⟩ := away hg xg hq' dq' off (same ▸ lg)
      have ten := share hu (same ▸ lg) lf
      have := most hf xf
      have := most hg xg
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg, xg, full hg xg (by omega), by omega⟩, qg⟩
    have c := card_le_card sub
    rw [card_erase_of_mem (mem_filter.mpr ⟨(arm_mem (ln q)).1, ql⟩)] at c
    change degree E q - 1 ≤ _ at c
    omega

end Petals.Quarter
