import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Petals.Quarter
open Finset

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]

/-- What the nine-line argument uses. Points of N lie on nine lines of four points. T marks
the rich points. Every set in F has five points of N on five different lines. -/
structure Frame (T N : Finset V) (F : Finset (Finset V)) (ln : V → L) : Prop where
  size : Fintype.card L = 9
  sub : T ⊆ N
  line : ∀ l, (N.filter (ln · = l)).card ≤ 4
  inside : ∀ f ∈ F, f ⊆ N
  card : ∀ f ∈ F, f.card = 5
  five : ∀ f ∈ F, (f.image ln).card = 5
  lin : ∀ f ∈ F, ∀ g ∈ F, ∀ y z, y ∈ f → z ∈ f → y ∈ g → z ∈ g → y ≠ z → f = g
  meet : ∀ f ∈ F, ∀ g ∈ F, ∀ l, l ∈ f.image ln → l ∈ g.image ln →
    f.image ln ∪ g.image ln ≠ univ → ∃ p ∈ f, p ∈ g
  partner : ∀ {f}, f ∈ F → ∀ {q}, q ∈ T → q ∉ f → ln q ∈ f.image ln →
    ∃ g ∈ F, q ∈ g ∧ g.image ln = insert (ln q) (f.image ln)ᶜ
  many : ∀ q ∈ T, ∀ q' ∈ T, q ≠ q' → ln q = ln q' → 5 ≤ (F.filter (q ∈ ·)).card

namespace Frame
variable {T N : Finset V} {F : Finset (Finset V)} {ln : V → L} (H : Frame T N F ln)
include H

theorem inj {f : Finset V} (hf : f ∈ F) {y z : V} (hy : y ∈ f) (hz : z ∈ f)
    (h : ln y = ln z) : y = z :=
  card_image_iff.mp ((H.five f hf).trans (H.card f hf).symm) hy hz h

theorem compl {S : Finset L} (hS : S.card = 5) : Sᶜ.card = 4 := by
  rw [card_compl, H.size, hS]

/-- A chosen set for each covered point. -/
structure Reps (T : Finset V) (F : Finset (Finset V)) (ln : V → L) (S : Finset L)
    (Q : Finset V) (a : V → Finset V) : Prop where
  small : S.card = 5
  rich : ∀ q ∈ Q, q ∈ T
  on : ∀ q ∈ Q, ln q ∈ S
  mem : ∀ q ∈ Q, a q ∈ F
  self : ∀ q ∈ Q, q ∈ a q
  type : ∀ q ∈ Q, (a q).image ln = insert (ln q) Sᶜ

variable {S : Finset L} {Q : Finset V} {a : V → Finset V}

omit H [DecidableEq V] in
theorem Reps.back (R : Reps T F ln S Q a) {q y : V} (hq : q ∈ Q) (hy : y ∈ a q)
    (hS : ln y ∈ S) : ln y = ln q := by
  have h := R.type q hq ▸ mem_image_of_mem ln hy
  rcases mem_insert.mp h with h | h
  · exact h
  · exact absurd hS (mem_compl.mp h)

theorem reps_inj (R : Reps T F ln S Q a) {q r : V} (hq : q ∈ Q) (hr : r ∈ Q)
    (h : a q = a r) : q = r := by
  have m : r ∈ a q := h ▸ R.self r hr
  exact H.inj (R.mem q hq) (R.self q hq) m (R.back hq m (R.on r hr)).symm

theorem reps_two (R : Reps T F ln S Q a) {q r y z : V} (hq : q ∈ Q) (hr : r ∈ Q)
    (yq : y ∈ a q) (zq : z ∈ a q) (yr : y ∈ a r) (zr : z ∈ a r) (ne : y ≠ z) : q = r :=
  H.reps_inj R hq hr (H.lin _ (R.mem q hq) _ (R.mem r hr) y z yq zq yr zr ne)

theorem reps_meet (R : Reps T F ln S Q a) {q r : V} (hq : q ∈ Q) (hr : r ∈ Q) (ne : q ≠ r) :
    ∃ p ∈ a q, p ∈ a r ∧ ln p ∈ Sᶜ := by
  obtain ⟨l, hl⟩ : Sᶜ.Nonempty := card_pos.mp (by rw [H.compl R.small]; omega)
  have big : (a q).image ln ∪ (a r).image ln ≠ univ := by
    intro h
    have c := congrArg Finset.card h
    rw [card_univ, H.size, R.type q hq, R.type r hr] at c
    have s : insert (ln q) Sᶜ ∪ insert (ln r) Sᶜ ⊆ insert (ln q) (insert (ln r) Sᶜ) := by
      intro m; simp only [mem_union, mem_insert]; tauto
    have := card_le_card s
    have := card_insert_le (ln q) (insert (ln r) Sᶜ)
    have := card_insert_le (ln r) Sᶜ
    have := H.compl R.small
    omega
  obtain ⟨p, pq, pr⟩ := H.meet _ (R.mem q hq) _ (R.mem r hr) l
    (by rw [R.type q hq]; exact mem_insert_of_mem hl)
    (by rw [R.type r hr]; exact mem_insert_of_mem hl) big
  refine ⟨p, pq, pr, mem_compl.mpr fun hp => ne ?_⟩
  have e1 := H.inj (R.mem q hq) pq (R.self q hq) (R.back hq pq hp)
  have e2 := H.inj (R.mem r hr) pr (R.self r hr) (R.back hr pr hp)
  exact e1.symm.trans e2

omit H [DecidableEq V] in
theorem Reps.hits (R : Reps T F ln S Q a) {q : V} (hq : q ∈ Q) {l : L} (hl : l ∉ S) :
    ∃ p ∈ a q, ln p = l := by
  have : l ∈ (a q).image ln := by
    rw [R.type q hq]; exact mem_insert_of_mem (mem_compl.mpr hl)
  exact mem_image.mp this

/-- If all chosen sets share a point, there are at most four. -/
theorem all_through (R : Reps T F ln S Q a) {z : V} (hz : ln z ∉ S)
    (all : ∀ q ∈ Q, z ∈ a q) : Q.card ≤ 4 := by
  obtain ⟨l, hl⟩ : (Sᶜ.erase (ln z)).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem (mem_compl.mpr hz), H.compl R.small]; omega)
  have hl' : l ∉ S := mem_compl.mp (mem_of_mem_erase hl)
  have hit (q : V) : ∃ p, q ∈ Q → p ∈ a q ∧ ln p = l := by
    by_cases hq : q ∈ Q
    · obtain ⟨p, h⟩ := R.hits hq hl'; exact ⟨p, fun _ => h⟩
    · exact ⟨q, fun h => (hq h).elim⟩
  choose p hp using hit
  refine (card_le_card_of_injOn p (fun q hq => ?_) ?_).trans (H.line l)
  · exact mem_filter.mpr ⟨H.inside _ (R.mem q hq) (hp q hq).1, (hp q hq).2⟩
  · intro q hq r hr h
    have h' : p q = p r := h
    refine H.reps_two R hq hr (all q hq) (hp q hq).1 (all r hr) (h' ▸ (hp r hr).1) fun e => ?_
    exact (mem_erase.mp hl).1 (e ▸ (hp q hq).2).symm

/-- If a chosen set misses z, at most three contain z. -/
theorem few_through (R : Reps T F ln S Q a) {z : V} (hz : ln z ∉ S) {o : V} (ho : o ∈ Q)
    (miss : z ∉ a o) : (Q.filter (z ∈ a ·)).card ≤ 3 := by
  have hit (q : V) : ∃ p, q ∈ Q → z ∈ a q → p ∈ a q ∧ p ∈ a o ∧ ln p ∈ Sᶜ := by
    by_cases hq : q ∈ Q ∧ z ∈ a q
    · obtain ⟨p, h⟩ := H.reps_meet R hq.1 ho (fun e => miss (e ▸ hq.2))
      exact ⟨p, fun _ _ => h⟩
    · exact ⟨q, fun h h' => (hq ⟨h, h'⟩).elim⟩
  choose p hp using hit
  have c : (Sᶜ.erase (ln z)).card = 3 := by
    rw [card_erase_of_mem (mem_compl.mpr hz), H.compl R.small]
  rw [← c]
  refine card_le_card_of_injOn (fun q => ln (p q)) (fun q hq => ?_) ?_
  · obtain ⟨hq, zq⟩ := mem_filter.mp hq
    obtain ⟨h1, h2, h3⟩ := hp q hq zq
    exact mem_erase.mpr ⟨fun e => miss (H.inj (R.mem q hq) h1 zq e ▸ h2), h3⟩
  · intro q hq r hr h
    obtain ⟨hq, zq⟩ := mem_filter.mp hq
    obtain ⟨hr, zr⟩ := mem_filter.mp hr
    obtain ⟨h1, h2, _⟩ := hp q hq zq
    obtain ⟨g1, g2, _⟩ := hp r hr zr
    have e : p q = p r := H.inj (R.mem o ho) h2 g2 h
    exact H.reps_two R hq hr zq h1 zr (e ▸ g1) fun e' => miss (e' ▸ h2)

theorem nine_reps (R : Reps T F ln S Q a) : Q.card ≤ 9 := by
  rcases Q.eq_empty_or_nonempty with h | ⟨o, ho⟩
  · simp [h]
  by_cases all : ∃ z, ln z ∉ S ∧ ∀ q ∈ Q, z ∈ a q
  · obtain ⟨z, hz, h⟩ := all
    exact (H.all_through R hz h).trans (by omega)
  have hit (q : V) : ∃ p, q ∈ Q → q ≠ o → p ∈ a q ∧ p ∈ a o ∧ ln p ∈ Sᶜ := by
    by_cases hq : q ∈ Q ∧ q ≠ o
    · obtain ⟨p, h⟩ := H.reps_meet R hq.1 ho hq.2; exact ⟨p, fun _ _ => h⟩
    · exact ⟨q, fun h h' => (hq ⟨h, h'⟩).elim⟩
  choose p hp using hit
  have count : (Q.erase o).card ≤ 2 * (Sᶜ).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun q => ln (p q))
      (fun q hq => (hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1).2.2) 2 fun l hl => ?_
    obtain ⟨z, zo, rfl⟩ := R.hits ho (mem_compl.mp hl)
    obtain ⟨u, hu, zu⟩ : ∃ u ∈ Q, z ∉ a u := by
      by_contra! h; exact all ⟨z, mem_compl.mp hl, h⟩
    have three := H.few_through R (mem_compl.mp hl) hu zu
    have sub : insert o ((Q.erase o).filter fun q => ln (p q) = ln z) ⊆ Q.filter (z ∈ a ·) := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact mem_filter.mpr ⟨ho, zo⟩
      · obtain ⟨hq, e⟩ := mem_filter.mp hq
        obtain ⟨no, hq⟩ := mem_erase.mp hq
        obtain ⟨h1, h2, _⟩ := hp q hq no
        exact mem_filter.mpr ⟨hq, H.inj (R.mem o ho) h2 zo e ▸ h1⟩
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp)] at this
    omega
  rw [card_erase_of_mem ho, H.compl R.small] at count
  omega

/-- The set at z that avoids a chosen set runs through the other chosen points missing z. -/
theorem dodge (R : Reps T F ln S Q a) {z : V} (zT : z ∈ T) (hz : ln z ∉ S) {q : V}
    (hq : q ∈ Q) (miss : z ∉ a q) :
    ∃ e ∈ F, z ∈ e ∧ ln q ∉ e.image ln ∧ ∀ r ∈ Q, z ∉ a r → ln r ≠ ln q → r ∈ e := by
  obtain ⟨e, he, ze, te⟩ := H.partner (R.mem q hq) zT miss
    (by rw [R.type q hq]; exact mem_insert_of_mem (mem_compl.mpr hz))
  rw [R.type q hq] at te
  have ne : ln q ≠ ln z := fun h => hz (h ▸ R.on q hq)
  refine ⟨e, he, ze, by simp [te, ne], fun r hr mr nr => ?_⟩
  have rS := R.on r hr
  have big : e.image ln ∪ (a r).image ln ≠ univ := by
    intro h
    have : ln q ∈ e.image ln ∪ (a r).image ln := h ▸ mem_univ _
    rw [te, R.type r hr] at this
    simp only [mem_union, mem_insert, mem_compl, not_or, not_not] at this
    have := R.on q hq
    tauto
  obtain ⟨p, pe, pr⟩ := H.meet e he _ (R.mem r hr) (ln z) (mem_image_of_mem _ ze)
    (by rw [R.type r hr]; exact mem_insert_of_mem (mem_compl.mpr hz)) big
  have pS : ln p ∈ S := by
    by_contra h
    have h1 := te ▸ mem_image_of_mem ln pe
    simp only [mem_insert, mem_compl, not_or, not_not] at h1
    rcases h1 with h1 | h1
    · exact mr (H.inj he pe ze h1 ▸ pr)
    · exact h h1.2
  rwa [H.inj (R.mem r hr) pr (R.self r hr) (R.back hr pr pS)] at pe

/-- Chosen sets missing z: at most two, or all their points are on one line. -/
theorem missing (R : Reps T F ln S Q a) {z : V} (zT : z ∈ T) (hz : ln z ∉ S) :
    (Q.filter (z ∉ a ·)).card ≤ 2 ∨ ∃ m, ∀ q ∈ Q, z ∉ a q → ln q = m := by
  by_cases two : ∃ q ∈ Q, z ∉ a q ∧ ∃ r ∈ Q, z ∉ a r ∧ ln q ≠ ln r
  · left
    obtain ⟨q, hq, mq, r, hr, mr, ne⟩ := two
    obtain ⟨e, he, ze, te, pe⟩ := H.dodge R zT hz hq mq
    obtain ⟨g, hg, zg, tg, pg⟩ := H.dodge R zT hz hr mr
    refine (card_le_card (t := {q, r}) fun u hu => ?_).trans card_le_two
    obtain ⟨hu, mu⟩ := mem_filter.mp hu
    rw [mem_insert, mem_singleton]
    by_cases e1 : ln u = ln q
    · exact Or.inl (H.inj hg (pg u hu mu (e1 ▸ ne)) (pg q hq mq ne) e1)
    by_cases e2 : ln u = ln r
    · exact Or.inr (H.inj he (pe u hu mu e1) (pe r hr mr ne.symm) e2)
    have zu : z ≠ u := fun h => hz (h ▸ R.on u hu)
    have := H.lin e he g hg z u ze (pe u hu mu e1) zg (pg u hu mu e2) zu
    exact absurd (this ▸ mem_image_of_mem ln (pg q hq mq ne)) te
  · right
    by_cases h : ∃ q ∈ Q, z ∉ a q
    · obtain ⟨q, hq, mq⟩ := h
      refine ⟨ln q, fun r hr mr => ?_⟩
      by_contra ne
      exact two ⟨r, hr, mr, q, hq, mq, ne⟩
    · refine ⟨ln z, fun q hq mq => (h ⟨q, hq, mq⟩).elim⟩

theorem both_through (R : Reps T F ln S Q a) {y z : V} (ne : y ≠ z) :
    ((Q.filter (y ∈ a ·)) ∩ (Q.filter (z ∈ a ·))).card ≤ 1 := by
  refine card_le_one.mpr fun q hq r hr => ?_
  simp only [mem_inter, mem_filter] at hq hr
  exact H.reps_two R hq.1.1 hr.1.1 hq.1.2 hq.2.2 hr.1.2 hr.2.2 ne

omit H [DecidableEq V] [DecidableEq L] [Fintype L] in
theorem split (Q : Finset V) (p : V → Prop) [DecidablePred p] :
    (Q.filter p).card + (Q.filter (¬ p ·)).card = Q.card :=
  card_filter_add_card_filter_not p

/-- With two rich points off S there are at most six chosen sets. -/
theorem six_reps (R : Reps T F ln S Q a) {y z : V} (yT : y ∈ T) (zT : z ∈ T) (ne : y ≠ z)
    (hy : ln y ∉ S) (hz : ln z ∉ S) : Q.card ≤ 6 := by
  by_cases ay : ∀ q ∈ Q, y ∈ a q
  · exact (H.all_through R hy ay).trans (by omega)
  by_cases az : ∀ q ∈ Q, z ∈ a q
  · exact (H.all_through R hz az).trans (by omega)
  push Not at ay az
  obtain ⟨u, hu, mu⟩ := ay
  obtain ⟨w, hw, mw⟩ := az
  have ty := H.few_through R hy hu mu
  have tz := H.few_through R hz hw mw
  have sy := split Q (y ∈ a ·)
  have sz := split Q (z ∈ a ·)
  rcases H.missing R yT hy with h | ⟨m, hm⟩
  · omega
  rcases H.missing R zT hz with h | ⟨k, hk⟩
  · omega
  by_cases e : m = k
  · subst e
    have one := H.both_through R ne
    have four : (Q.filter (ln · = m)).card ≤ 4 :=
      (card_le_card (filter_subset_filter _ fun q hq => H.sub (R.rich q hq))).trans (H.line m)
    have sm := split Q (ln · = m)
    have sub : Q.filter (¬ ln · = m) ⊆ (Q.filter (y ∈ a ·)) ∩ (Q.filter (z ∈ a ·)) := by
      intro q hq
      obtain ⟨hq, nq⟩ := mem_filter.mp hq
      simp only [mem_inter, mem_filter]
      exact ⟨⟨hq, by_contra fun h => nq (hm q hq h)⟩, hq, by_contra fun h => nq (hk q hq h)⟩
    have := card_le_card sub
    omega
  · have sub : Q.filter (y ∉ a ·) ⊆ Q.filter (z ∈ a ·) := by
      intro q hq
      obtain ⟨hq, nq⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq, by_contra fun h => e ((hm q hq nq).symm.trans (hk q hq h))⟩
    have := card_le_card sub
    omega

/-- With at most two rich points per line and three rich points off S, at most four. -/
theorem four_reps (R : Reps T F ln S Q a) (thin : ∀ l, (T.filter (ln · = l)).card ≤ 2)
    (three : 3 ≤ (T.filter (ln · ∉ S)).card) : Q.card ≤ 4 := by
  by_contra! big
  obtain ⟨U, sub, cU⟩ := exists_subset_card_eq three
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := card_eq_three.mp cU
  have fact (z : V) (hz : z ∈ ({u, v, w} : Finset V)) :
      (Q.filter (z ∈ a ·)).card ≤ 3 ∧ Q.card ≤ (Q.filter (z ∈ a ·)).card + 2 := by
    obtain ⟨zT, zS⟩ := mem_filter.mp (sub hz)
    have s := split Q (z ∈ a ·)
    constructor
    · by_cases az : ∀ q ∈ Q, z ∈ a q
      · have := H.all_through R zS az; omega
      · push Not at az
        obtain ⟨o, ho, mo⟩ := az
        exact H.few_through R zS ho mo
    · rcases H.missing R zT zS with h | ⟨m, hm⟩
      · omega
      · have : Q.filter (z ∉ a ·) ⊆ T.filter (ln · = m) := by
          intro q hq
          obtain ⟨hq, nq⟩ := mem_filter.mp hq
          exact mem_filter.mpr ⟨R.rich q hq, hm q hq nq⟩
        have := (card_le_card this).trans (thin m)
        omega
  have fu := fact u (by simp)
  have fv := fact v (by simp)
  have fw := fact w (by simp)
  have iuv := H.both_through R uv
  have iuw := H.both_through R uw
  have ivw := H.both_through R vw
  have c1 := card_union_add_card_inter (Q.filter (u ∈ a ·)) (Q.filter (v ∈ a ·))
  have c2 := card_union_add_card_inter (Q.filter (u ∈ a ·) ∪ Q.filter (v ∈ a ·))
    (Q.filter (w ∈ a ·))
  have c3 : ((Q.filter (u ∈ a ·) ∪ Q.filter (v ∈ a ·)) ∩ Q.filter (w ∈ a ·)).card ≤ 2 := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (by omega)
  have c4 : ((Q.filter (u ∈ a ·) ∪ Q.filter (v ∈ a ·)) ∪ Q.filter (w ∈ a ·)).card ≤ Q.card :=
    card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (filter_subset _ _))
  omega

end Frame
end Petals.Quarter
