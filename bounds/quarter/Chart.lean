import four.Support
import quarter.Bound

namespace Petals.Quarter
open Finset Four

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x : V} {D : ℕ}

/-- The sets at x without x, with a nonzero symbol for each of their points. -/
structure Chart (E : Finset (Finset V)) (x : V) (ln : Fin D → Finset V)
    (c : Fin D → V → Fin 5) : Prop where
  arm : ∀ l, x ∉ ln l ∧ insert x (ln l) ∈ E
  all : ∀ e ∈ E, x ∈ e → ∃ l, e = insert x (ln l)
  dis : ∀ {l m y}, y ∈ ln l → y ∈ ln m → l = m
  nz : ∀ {l y}, y ∈ ln l → c l y ≠ 0
  inj : ∀ {l y z}, y ∈ ln l → z ∈ ln l → c l y = c l z → y = z

theorem exists_chart (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (dx : degree E x = D) :
    ∃ (ln : Fin D → Finset V) (c : Fin D → V → Fin 5), Chart E x ln c ∧
      ∀ F : Finset V → ℤ, ∑ e ∈ arms E x, F (e.erase x) = ∑ l, F (ln l) := by
  have card : Fintype.card (arms E x) = D := by rw [Fintype.card_coe]; exact dx
  let σ : Fin D ≃ arms E x := (Fintype.equivFinOfCardEq card).symm
  have mem (l : Fin D) : (σ l).1 ∈ E ∧ x ∈ (σ l).1 := mem_filter.mp (σ l).2
  have code (l : Fin D) : ∃ c : V → Fin 5, ∀ y ∈ (σ l).1.erase x, c y ≠ 0 ∧
      ∀ z ∈ (σ l).1.erase x, c y = c z → y = z := by
    have h4 : ((σ l).1.erase x).card = 4 := by
      rw [card_erase_of_mem (mem l).2, uniform _ (mem l).1]
    let τ := equivFinOfCardEq h4
    refine ⟨fun y => if h : y ∈ (σ l).1.erase x then (τ ⟨y, h⟩).succ else 0, fun y hy => ?_⟩
    simp only [dite_eq_left hy]
    refine ⟨Fin.succ_ne_zero _, fun z hz h => ?_⟩
    rw [dite_eq_left hz] at h
    exact congrArg Subtype.val (τ.injective (Fin.succ_injective _ h))
  choose c hc using code
  refine ⟨fun l => (σ l).1.erase x, c, ⟨fun l => ⟨notMem_erase _ _, ?_⟩, fun e he hx => ?_, ?_,
    fun h => (hc _ _ h).1, fun h h' => (hc _ _ h).2 _ h'⟩, fun F => ?_⟩
  · rw [insert_erase (mem l).2]; exact (mem l).1
  · obtain ⟨l, hl⟩ := σ.surjective ⟨e, mem_filter.mpr ⟨he, hx⟩⟩
    exact ⟨l, by rw [hl, insert_erase hx]⟩
  · intro l m y hl hm
    by_contra ne
    have : (σ l).1 ≠ (σ m).1 := fun h => ne (σ.injective (Subtype.ext h))
    exact disjoint_left.mp (arm_pair lin x (σ l).2 (σ m).2 this) hl hm
  · rw [← sum_coe_sort (arms E x) fun e => F (e.erase x), ← Equiv.sum_comp σ]

/-- The word of a set. A set that avoids x has at most one point on each line. -/
def word (ln : Fin D → Finset V) (c : Fin D → V → Fin 5) (f : Finset V) : Word D :=
  fun l => (f ∩ ln l).sup (c l)

theorem forced_iff {k l s m : ℕ} : forced D k l s m = true ↔ m = 0 ∧ 1 ≤ s ∧ k + l - s < D := by
  simp only [forced, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, and_assoc]

namespace Chart
variable {ln : Fin D → Finset V} {c : Fin D → V → Fin 5} (H : Chart E x ln c)
include H

theorem unique (lin : Linear E) {f : Finset V} (hf : f ∈ E) (xf : x ∉ f) {l : Fin D} {y z : V}
    (hy : y ∈ f) (hz : z ∈ f) (ly : y ∈ ln l) (lz : z ∈ ln l) : y = z := by
  by_contra ne
  have a := (H.arm l).2
  exact lin.excludes a hf (fun e => xf (e ▸ mem_insert_self _ _)) (mem_insert_of_mem ly)
    (mem_insert_of_mem lz) hy ne hz

theorem word_eq (lin : Linear E) {f : Finset V} (hf : f ∈ E) (xf : x ∉ f) {l : Fin D} {y : V}
    (hy : y ∈ f) (ly : y ∈ ln l) : word ln c f l = c l y := by
  have : f ∩ ln l = {y} := by
    ext z; simp only [mem_inter, mem_singleton]
    exact ⟨fun h => H.unique lin hf xf h.1 hy h.2 ly, fun h => h ▸ ⟨hy, ly⟩⟩
  rw [word, this, sup_singleton]

theorem word_ne (lin : Linear E) {f : Finset V} (hf : f ∈ E) (xf : x ∉ f) {l : Fin D} :
    word ln c f l ≠ 0 ↔ ∃ y ∈ f, y ∈ ln l := by
  constructor
  · intro h
    by_contra! no
    have : f ∩ ln l = ∅ := eq_empty_of_forall_notMem fun y hy =>
      no y (mem_inter.mp hy).1 (mem_inter.mp hy).2
    rw [word, this] at h; exact h rfl
  · rintro ⟨y, hy, ly⟩
    rw [H.word_eq lin hf xf hy ly]; exact H.nz ly

theorem word_same (lin : Linear E) {f g : Finset V} (hf : f ∈ E) (xf : x ∉ f) (hg : g ∈ E)
    (xg : x ∉ g) {l : Fin D} :
    word ln c f l ≠ 0 ∧ word ln c g l = word ln c f l ↔ ∃ y ∈ f, y ∈ g ∧ y ∈ ln l := by
  constructor
  · rintro ⟨h, e⟩
    obtain ⟨y, hy, ly⟩ := (H.word_ne lin hf xf).mp h
    obtain ⟨z, hz, lz⟩ := (H.word_ne lin hg xg).mp (e ▸ h)
    rw [H.word_eq lin hf xf hy ly, H.word_eq lin hg xg hz lz] at e
    exact ⟨y, hy, H.inj lz ly e ▸ hz, ly⟩
  · rintro ⟨y, hy, gy, ly⟩
    rw [H.word_eq lin hf xf hy ly, H.word_eq lin hg xg gy ly]; exact ⟨H.nz ly, rfl⟩

/-- A set meets as many lines as it has points on them. -/
theorem met_word (lin : Linear E) {f : Finset V} (hf : f ∈ E) (xf : x ∉ f) :
    met (word ln c f) = (f.filter fun y => ∃ l, y ∈ ln l).card := by
  refine card_bij (fun l hl => ((H.word_ne lin hf xf).mp (mem_filter.mp hl).2).choose) ?_ ?_ ?_
  · intro l hl
    have h := ((H.word_ne lin hf xf).mp (mem_filter.mp hl).2).choose_spec
    exact mem_filter.mpr ⟨h.1, l, h.2⟩
  · intro l hl m hm e
    have h := ((H.word_ne lin hf xf).mp (mem_filter.mp hl).2).choose_spec
    have h' := ((H.word_ne lin hf xf).mp (mem_filter.mp hm).2).choose_spec
    exact H.dis h.2 (e ▸ h'.2)
  · intro y hy
    obtain ⟨hy, l, ly⟩ := mem_filter.mp hy
    have hl : word ln c f l ≠ 0 := (H.word_ne lin hf xf).mpr ⟨y, hy, ly⟩
    have hl' : l ∈ inner (word ln c f) := mem_filter.mpr ⟨mem_univ _, hl⟩
    have h := ((H.word_ne lin hf xf).mp hl).choose_spec
    exact ⟨l, hl', H.unique lin hf xf h.1 hy h.2 ly⟩

omit H in
theorem missed {f g : Word D} (h : met f + met g - common f g < D) :
    ∃ m, f m = 0 ∧ g m = 0 := by
  by_contra! no
  have u : inner f ∪ inner g = univ := eq_univ_iff_forall.mpr fun m => by
    simp only [inner, mem_union, mem_filter, mem_univ, true_and]
    by_cases e : f m = 0
    · exact Or.inr (no m e)
    · exact Or.inl e
  have i : inner f ∩ inner g = univ.filter fun l => f l ≠ 0 ∧ g l ≠ 0 := by
    ext m; simp [inner]
  have := card_union_add_card_inter (inner f) (inner g)
  rw [u, i, card_univ, Fintype.card_fin] at this
  unfold met common at h
  omega

/-- Two sets on a common line that leave out some line have a common point. -/
theorem touch (lin : Linear E) (free : CrownFree E) {f g : Finset V} (hf : f ∈ E) (xf : x ∉ f)
    (hg : g ∈ E) (xg : x ∉ g) {l : Fin D} (fl : word ln c f l ≠ 0) (gl : word ln c g l ≠ 0)
    (h : met (word ln c f) + met (word ln c g) - common (word ln c f) (word ln c g) < D) :
    ∃ y ∈ f, y ∈ g := by
  by_contra! no
  obtain ⟨m, fm, gm⟩ := missed h
  have hit {e : Finset V} (he : e ∈ E) (xe : x ∉ e) (h : word ln c e l ≠ 0) :
      ¬ Disjoint e (insert x (ln l)) := by
    obtain ⟨y, hy, ly⟩ := (H.word_ne lin he xe).mp h
    exact not_disjoint_iff.mpr ⟨y, hy, mem_insert_of_mem ly⟩
  have off {e : Finset V} (he : e ∈ E) (xe : x ∉ e) (h : word ln c e m = 0) :
      Disjoint (insert x (ln m)) e := by
    refine disjoint_left.mpr fun y hy ye => ?_
    rcases mem_insert.mp hy with rfl | hy
    · exact xe ye
    · exact (H.word_ne lin he xe).mpr ⟨y, ye, hy⟩ h
  have ne : insert x (ln m) ≠ insert x (ln l) := by
    intro e
    obtain ⟨y, hy, ly⟩ := (H.word_ne lin hf xf).mp fl
    have : y ∈ insert x (ln m) := e ▸ mem_insert_of_mem ly
    exact disjoint_left.mp (off hf xf fm) this hy
  exact free _ (H.arm l).2 _ (H.arm m).2 f hf g hg ne (fun e => xf (e ▸ mem_insert_self _ _))
    (fun e => xg (e ▸ mem_insert_self _ _))
    (not_disjoint_iff.mpr ⟨x, mem_insert_self _ _, mem_insert_self _ _⟩) (hit hf xf fl)
    (hit hg xg gl) (off hf xf fm) (off hg xg gm) (disjoint_left.mpr no)

/-- A forced pair has a common point off all lines. -/
theorem outer_point (lin : Linear E) (free : CrownFree E) {f g : Finset V} (hf : f ∈ E)
    (xf : x ∉ f) (hg : g ∈ E) (xg : x ∉ g) (h : forced D (met (word ln c f)) (met (word ln c g))
      (common (word ln c f) (word ln c g)) (agree (word ln c f) (word ln c g)) = true) :
    ∃ y ∈ f, y ∈ g ∧ ¬ ∃ l, y ∈ ln l := by
  obtain ⟨h0, h1, h2⟩ := forced_iff.mp h
  obtain ⟨l, hl⟩ := card_pos.mp h1
  obtain ⟨fl, gl⟩ := (mem_filter.mp hl).2
  obtain ⟨y, fy, gy⟩ := H.touch lin free hf xf hg xg fl gl h2
  refine ⟨y, fy, gy, fun ⟨m, my⟩ => ?_⟩
  have := (H.word_same lin hf xf hg xg).mpr ⟨y, fy, gy, my⟩
  exact (card_pos.mpr ⟨m, mem_filter.mpr ⟨mem_univ m, this⟩⟩).ne' h0

theorem agree_le (lin : Linear E) {f g : Finset V} (hf : f ∈ E) (xf : x ∉ f) (hg : g ∈ E)
    (xg : x ∉ g) (ne : f ≠ g) : agree (word ln c f) (word ln c g) ≤ 1 := by
  refine card_le_one.mpr fun l hl m hm => ?_
  obtain ⟨y, fy, gy, ly⟩ := (H.word_same lin hf xf hg xg).mp (mem_filter.mp hl).2
  obtain ⟨z, fz, gz, mz⟩ := (H.word_same lin hf xf hg xg).mp (mem_filter.mp hm).2
  by_contra lm
  exact lin.excludes hf hg ne.symm fy fz gy (fun e => lm (H.dis ly (e ▸ mz))) gz

end Chart
end Petals.Quarter
