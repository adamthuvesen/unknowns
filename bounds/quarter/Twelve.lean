import quarter.Frame

namespace Petals.Quarter.Frame
open Finset

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
variable {T N : Finset V} {F : Finset (Finset V)} {ln : V → L} (H : Frame T N F ln)
include H

/-- The rich points on the lines of S that carry a set of the matching type. -/
private theorem reps {S : Finset L} (hS : S.card = 5) :
    ∃ Q a, Reps T F ln S Q a ∧
      ∀ b ∈ F, b.image ln = S → ∀ q ∈ T, ln q ∈ S → q ∉ b → q ∈ Q := by
  classical
  let good (q : V) (g : Finset V) := g ∈ F ∧ q ∈ g ∧ g.image ln = insert (ln q) Sᶜ
  let Q := T.filter fun q => ln q ∈ S ∧ ∃ g, good q g
  have pick (q : V) : ∃ g, q ∈ Q → good q g := by
    by_cases hq : q ∈ Q
    · obtain ⟨g, hg⟩ := (mem_filter.mp hq).2.2; exact ⟨g, fun _ => hg⟩
    · exact ⟨∅, fun h => (hq h).elim⟩
  choose a ha using pick
  refine ⟨Q, a, ⟨hS, fun q hq => (mem_filter.mp hq).1, fun q hq => (mem_filter.mp hq).2.1,
    fun q hq => (ha q hq).1, fun q hq => (ha q hq).2.1, fun q hq => (ha q hq).2.2⟩, ?_⟩
  intro b hb tb q hq hS off
  obtain ⟨g, hg, qg, tg⟩ := H.partner hb hq off (tb ▸ hS)
  exact mem_filter.mpr ⟨hq, hS, g, hg, qg, tb ▸ tg⟩

private theorem common {b c : Finset V} (hb : b ∈ F) (hc : c ∈ F) (ne : b ≠ c) :
    (b ∩ c).card ≤ 1 := by
  refine card_le_one.mpr fun y hy z hz => ?_
  by_contra h
  simp only [mem_inter] at hy hz
  exact ne (H.lin b hb c hc y z hy.1 hz.1 hy.2 hz.2 h)

/-- Two sets of type S leave at most one point uncovered. -/
private theorem uncovered {S : Finset L} {Q : Finset V}
    (cover : ∀ b ∈ F, b.image ln = S → ∀ q ∈ T, ln q ∈ S → q ∉ b → q ∈ Q)
    {b c : Finset V} (hb : b ∈ F) (hc : c ∈ F) (ne : b ≠ c)
    (tb : b.image ln = S) (tc : c.image ln = S) :
    (T.filter (ln · ∈ S)).card ≤ Q.card + 1 := by
  have sub : T.filter (ln · ∈ S) ⊆ Q ∪ (b ∩ c) := by
    intro q hq
    obtain ⟨hq, qS⟩ := mem_filter.mp hq
    by_contra h
    simp only [mem_union, mem_inter, not_or, not_and_or] at h
    rcases h.2 with h' | h'
    · exact h.1 (cover b hb tb q hq qS h')
    · exact h.1 (cover c hc tc q hq qS h')
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (H.common hb hc ne) _)

omit H [DecidableEq V] in
/-- Counting over a type and its partner counts the shared line twice. -/
private theorem count (S : Finset L) {l : L} (hl : l ∈ S) :
    (T.filter (ln · ∈ S)).card + (T.filter (ln · ∈ insert l Sᶜ)).card
      = T.card + (T.filter (ln · = l)).card ∧
    (T.filter (ln · ∈ insert l Sᶜ)).card
      = (T.filter (ln · ∉ S)).card + (T.filter (ln · = l)).card := by
  classical
  have h1 := card_filter_add_card_filter_not (s := T) (ln · ∈ S)
  have h2 : T.filter (ln · ∈ insert l Sᶜ) = T.filter (ln · ∉ S) ∪ T.filter (ln · = l) := by
    ext q; simp only [mem_filter, mem_union, mem_insert, mem_compl]; tauto
  have h3 : Disjoint (T.filter (ln · ∉ S)) (T.filter (ln · = l)) := by
    rw [disjoint_filter]; rintro q _ h rfl; exact h hl
  rw [h2, card_union_of_disjoint h3]
  constructor <;> omega

omit H [DecidableEq V] [DecidableEq L] [Fintype L] in
private theorem two_of {p : V → Prop} [DecidablePred p] (h : 2 ≤ (T.filter p).card) :
    ∃ y ∈ T, ∃ z ∈ T, y ≠ z ∧ p y ∧ p z := by
  obtain ⟨y, hy, z, hz, ne⟩ := one_lt_card.mp h
  exact ⟨y, (mem_filter.mp hy).1, z, (mem_filter.mp hz).1, ne, (mem_filter.mp hy).2,
    (mem_filter.mp hz).2⟩

omit H [DecidableEq V] in
private theorem partner_partner (S : Finset L) {l : L} (hl : l ∈ S) :
    insert l (insert l Sᶜ)ᶜ = S := by
  ext m; simp only [mem_insert, mem_compl, not_or, not_not]
  constructor
  · rintro (rfl | h); exacts [hl, h.2]
  · intro h; by_cases e : m = l
    · exact Or.inl e
    · exact Or.inr ⟨e, h⟩

private theorem partner_card {S : Finset L} (hS : S.card = 5) {l : L} (hl : l ∈ S) :
    (insert l Sᶜ).card = 5 := by
  rw [card_insert_of_notMem (by simpa using hl), H.compl hS]

/-- Case one: both partner types occur twice. -/
private theorem both_twice {b c d e : Finset V} (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (he : e ∈ F) (bc : b ≠ c) (de : d ≠ e) (tc : c.image ln = b.image ln) {l : L}
    (hl : l ∈ b.image ln) (rich : 2 ≤ (T.filter (ln · = l)).card)
    (td : d.image ln = insert l (b.image ln)ᶜ) (te : e.image ln = insert l (b.image ln)ᶜ) :
    T.card ≤ 12 := by
  obtain ⟨Q, a, R, cover⟩ := H.reps (H.five b hb)
  obtain ⟨Q', a', R', cover'⟩ := H.reps (H.partner_card (H.five b hb) hl)
  have u := H.uncovered cover hb hc bc rfl tc
  have u' := H.uncovered cover' hd he de td te
  obtain ⟨c1, c2⟩ := count (T := T) (ln := ln) _ hl
  have c2' := card_filter_add_card_filter_not (s := T) (ln · ∈ insert l (b.image ln)ᶜ)
  have n := H.nine_reps R
  have n' := H.nine_reps R'
  by_cases h : 2 ≤ (T.filter (ln · ∉ b.image ln)).card
  · by_cases h' : 2 ≤ (T.filter (ln · ∉ insert l (b.image ln)ᶜ)).card
    · obtain ⟨y, hy, z, hz, ne, py, pz⟩ := two_of h
      obtain ⟨y', hy', z', hz', ne', py', pz'⟩ := two_of h'
      have := H.six_reps R hy hz ne py pz
      have := H.six_reps R' hy' hz' ne' py' pz'
      omega
    · omega
  · omega

/-- If some line has three rich points, case one applies. -/
private theorem thin (big : 12 < T.card) (l : L) : (T.filter (ln · = l)).card ≤ 2 := by
  by_contra! h
  obtain ⟨p, hp, q, hq, r, hr, pq, pr, qr⟩ := two_lt_card.mp h
  simp only [mem_filter] at hp hq hr
  obtain ⟨hp, ep⟩ := hp
  obtain ⟨hq, eq⟩ := hq
  obtain ⟨hr, er⟩ := hr
  have many := H.many p hp q hq pq (ep.trans eq.symm)
  obtain ⟨f, hf⟩ : (F.filter (p ∈ ·)).Nonempty := card_pos.mp (by omega)
  obtain ⟨hf, pf⟩ := mem_filter.mp hf
  have lf : l ∈ f.image ln := ep ▸ mem_image_of_mem ln pf
  have apart {g : Finset V} (hg : g ∈ F) {y z : V} (hy : y ∈ g) (ey : ln y = l) (ez : ln z = l)
      (ne : y ≠ z) : z ∉ g := fun hz => ne (H.inj hg hy hz (ey.trans ez.symm))
  obtain ⟨g, hg, qg, tg⟩ := H.partner hf hq (apart hf pf ep eq pq) (eq ▸ lf)
  obtain ⟨g', hg', rg', tg'⟩ := H.partner hf hr (apart hf pf ep er pr) (er ▸ lf)
  rw [eq] at tg
  rw [er] at tg'
  have lg : l ∈ g.image ln := tg ▸ mem_insert_self _ _
  obtain ⟨f', hf', rf', tf'⟩ := H.partner hg hr (apart hg qg eq er qr) (er ▸ lg)
  rw [er, tg, partner_partner _ lf] at tf'
  have ne1 : f ≠ f' := fun e => apart hf pf ep er pr (e ▸ rf')
  have ne2 : g ≠ g' := fun e => apart hg qg eq er qr (e ▸ rg')
  have := H.both_twice hf hf' hg hg' ne1 ne2 tf' lf (by omega) tg tg'
  omega

omit H [DecidableEq V] [Fintype L] in
private theorem lines (S : Finset L) (h : ∀ l, (T.filter (ln · = l)).card ≤ 2) :
    (T.filter (ln · ∈ S)).card ≤ 2 * S.card := by
  refine card_le_mul_card_image_of_maps_to (f := ln) (fun q hq => (mem_filter.mp hq).2) 2
    fun l _ => (card_le_card fun q hq => ?_).trans (h l)
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩

/-- Case two: one type occurs once and its partner twice. -/
private theorem one_twice (thin : ∀ l, (T.filter (ln · = l)).card ≤ 2) {b d e : Finset V}
    (hb : b ∈ F) (hd : d ∈ F) (he : e ∈ F) (de : d ≠ e) {l : L} (hl : l ∈ b.image ln)
    (only : ∀ c ∈ F, c.image ln = b.image ln → c = b)
    (rich : 2 ≤ (T.filter (ln · = l)).card)
    (td : d.image ln = insert l (b.image ln)ᶜ) (te : e.image ln = insert l (b.image ln)ᶜ) :
    T.card ≤ 12 := by
  obtain ⟨Q, a, R, cover⟩ := H.reps (H.five b hb)
  obtain ⟨Q', a', R', cover'⟩ := H.reps (H.partner_card (H.five b hb) hl)
  have u' := H.uncovered cover' hd he de td te
  obtain ⟨c1, c2⟩ := count (T := T) (ln := ln) _ hl
  have c2' := card_filter_add_card_filter_not (s := T) (ln · ∈ insert l (b.image ln)ᶜ)
  have tl := thin l
  have four := H.compl (H.five b hb)
  have eight : (T.filter (ln · ∉ b.image ln)).card ≤ 8 := by
    have := lines (b.image ln)ᶜ thin
    simp only [mem_compl] at this
    omega
  -- off b, each line of S has at most one rich point
  let P := (T.filter (ln · ∈ b.image ln)).filter (· ∉ b)
  have PQ : P ⊆ Q := fun q hq => by
    obtain ⟨hq, off⟩ := mem_filter.mp hq
    obtain ⟨hq, qS⟩ := mem_filter.mp hq
    exact cover b hb rfl q hq qS off
  have P5 : P.card ≤ 5 := by
    rw [← H.five b hb]
    refine card_le_card_of_injOn ln (fun q hq => (mem_filter.mp (mem_filter.mp hq).1).2) ?_
    intro q hq r hr h
    by_contra ne
    have h' : ln q = ln r := h
    have rP := mem_filter.mp hr
    have rS := (mem_filter.mp rP.1).2
    have qQ := PQ hq
    have tq := R.type q qQ
    have ra : r ∉ a q := fun hr' => ne (H.inj (R.mem q qQ) (R.self q qQ) hr' h')
    obtain ⟨c, hc, rc, tc⟩ := H.partner (R.mem q qQ) (mem_filter.mp rP.1).1 ra
      (by rw [tq, h']; exact mem_insert_self _ _)
    rw [tq, h', partner_partner _ rS] at tc
    exact rP.2 (only c hc tc ▸ rc)
  have five : (T.filter (ln · ∈ b.image ln)).card ≤ 5 + P.card := by
    have s := card_filter_add_card_filter_not (s := T.filter (ln · ∈ b.image ln)) (· ∈ b)
    have : ((T.filter (ln · ∈ b.image ln)).filter (· ∈ b)).card ≤ b.card :=
      card_le_card fun q hq => (mem_filter.mp hq).2
    rw [H.card b hb] at this
    change _ + P.card = _ at s
    omega
  have PQ' := card_le_card PQ
  have big : 3 ≤ (T.filter (ln · ∉ b.image ln)).card → Q.card ≤ 4 := H.four_reps R thin
  have big' : 3 ≤ (T.filter (ln · ∉ insert l (b.image ln)ᶜ)).card → Q'.card ≤ 4 :=
    H.four_reps R' thin
  by_cases h : 3 ≤ (T.filter (ln · ∉ b.image ln)).card <;>
  by_cases h' : 3 ≤ (T.filter (ln · ∉ insert l (b.image ln)ᶜ)).card
  · have := big h; have := big' h'; omega
  · omega
  · have := big' h'; omega
  · omega

/-- Case three: every type on a rich line occurs once. Two rich lines are then impossible. -/
private theorem all_once (once : ∀ f ∈ F, ∀ g ∈ F, f.image ln = g.image ln →
      ∀ l ∈ f.image ln, 2 ≤ (T.filter (ln · = l)).card → f = g)
    {l m : L} (lm : l ≠ m) (rl : 2 ≤ (T.filter (ln · = l)).card)
    (rm : (T.filter (ln · = m)).card = 2) : False := by
  obtain ⟨p, hp, q, hq, pq, ep, eq⟩ := two_of rl
  have many := H.many p hp q hq pq (ep.trans eq.symm)
  -- a set through a rich line runs through one of its rich points
  have through {f : Finset V} (hf : f ∈ F) (hm : m ∈ f.image ln) :
      ∃ y ∈ T.filter (ln · = m), y ∈ f := by
    by_contra! no
    obtain ⟨y, hy, z, hz, yz, ey, ez⟩ := two_of rm.ge
    obtain ⟨g, hg, yg, tg⟩ := H.partner hf hy (no y (mem_filter.mpr ⟨hy, ey⟩)) (ey ▸ hm)
    obtain ⟨g', hg', zg', tg'⟩ := H.partner hf hz (no z (mem_filter.mpr ⟨hz, ez⟩)) (ez ▸ hm)
    rw [ey] at tg
    rw [ez] at tg'
    have same := once g hg g' hg' (tg.trans tg'.symm) m (tg ▸ mem_insert_self _ _) rm.ge
    exact yz (H.inj hg yg (same ▸ zg') (ey.trans ez.symm))
  have fact {f : Finset V} (hf : f ∈ F.filter (p ∈ ·)) : f ∈ F ∧ p ∈ f ∧ l ∈ f.image ln := by
    obtain ⟨hf, pf⟩ := mem_filter.mp hf
    exact ⟨hf, pf, ep ▸ mem_image_of_mem ln pf⟩
  have mate (f : Finset V) : ∃ g, f ∈ F.filter (p ∈ ·) →
      g ∈ F ∧ q ∈ g ∧ g.image ln = insert l (f.image ln)ᶜ := by
    by_cases hf : f ∈ F.filter (p ∈ ·)
    · obtain ⟨hf, pf, lf⟩ := fact hf
      have off : q ∉ f := fun h => pq (H.inj hf pf h (ep.trans eq.symm))
      obtain ⟨g, hg, qg, tg⟩ := H.partner hf hq off (eq ▸ lf)
      exact ⟨g, fun _ => ⟨hg, qg, eq ▸ tg⟩⟩
    · exact ⟨∅, fun h => (hf h).elim⟩
  choose g hg using mate
  have point (f : Finset V) : ∃ y, f ∈ F.filter (p ∈ ·) → y ∈ T.filter (ln · = m) ∧
      y ∈ (if m ∈ f.image ln then f else g f) := by
    by_cases hf : f ∈ F.filter (p ∈ ·)
    · by_cases hm : m ∈ f.image ln
      · obtain ⟨y, hy⟩ := through (fact hf).1 hm
        exact ⟨y, fun _ => by rw [ite_eq_left hm]; exact hy⟩
      · obtain ⟨y, hy⟩ := through (hg f hf).1 (by
          rw [(hg f hf).2.2]; exact mem_insert_of_mem (mem_compl.mpr hm))
        exact ⟨y, fun _ => by rw [ite_eq_right hm]; exact hy⟩
    · exact ⟨p, fun h => (hf h).elim⟩
  choose y hy using point
  have few : (F.filter (p ∈ ·)).card ≤ ((univ : Finset Bool) ×ˢ T.filter (ln · = m)).card := by
    refine card_le_card_of_injOn (fun f => (decide (m ∈ f.image ln), y f))
      (fun f hf => mem_product.mpr ⟨mem_univ _, (hy f hf).1⟩) ?_
    intro f hf f' hf' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have iff : m ∈ f.image ln ↔ m ∈ f'.image ln := decide_eq_decide.mp h1
    have a := hy f hf
    have a' := hy f' hf'
    have em := (mem_filter.mp a.1).2
    by_cases hm : m ∈ f.image ln
    · rw [ite_eq_left hm] at a
      rw [ite_eq_left (iff.mp hm)] at a'
      exact H.lin f (fact hf).1 f' (fact hf').1 p (y f) (fact hf).2.1 a.2 (fact hf').2.1
        (h2 ▸ a'.2) fun e => lm (ep.symm.trans ((congrArg ln e).trans em))
    · rw [ite_eq_right hm] at a
      rw [ite_eq_right (fun h => hm (iff.mpr h))] at a'
      have same := H.lin _ (hg f hf).1 _ (hg f' hf').1 q (y f) (hg f hf).2.1 a.2 (hg f' hf').2.1
        (h2 ▸ a'.2) fun e => lm (eq.symm.trans ((congrArg ln e).trans em))
      have ty : f.image ln = f'.image ln := by
        rw [← partner_partner _ (fact hf).2.2, ← partner_partner _ (fact hf').2.2,
          ← (hg f hf).2.2, ← (hg f' hf').2.2, same]
      exact once f (fact hf).1 f' (fact hf').1 ty l (fact hf).2.2 rl
  rw [card_product, card_univ, Fintype.card_bool, rm] at few
  omega

/-- At most twelve rich points. -/
theorem twelve : T.card ≤ 12 := by
  by_contra! big
  have thin := H.thin big
  have once : ∀ f ∈ F, ∀ g ∈ F, f.image ln = g.image ln →
      ∀ l ∈ f.image ln, 2 ≤ (T.filter (ln · = l)).card → f = g := by
    intro f hf g hg same l hl rich
    by_contra ne
    obtain ⟨y, hy, z, hz, yz, ey, ez⟩ := two_of rich
    obtain ⟨q, hq, eq, off⟩ : ∃ q ∈ T, ln q = l ∧ q ∉ f := by
      by_cases h : y ∈ f
      · exact ⟨z, hz, ez, fun h' => yz (H.inj hf h h' (ey.trans ez.symm))⟩
      · exact ⟨y, hy, ey, h⟩
    obtain ⟨b, hb, -, tb⟩ := H.partner hf hq off (eq ▸ hl)
    rw [eq] at tb
    have lb : l ∈ b.image ln := tb ▸ mem_insert_self _ _
    have tf : f.image ln = insert l (b.image ln)ᶜ := by rw [tb, partner_partner _ hl]
    have tg := same.symm.trans tf
    by_cases only : ∀ c ∈ F, c.image ln = b.image ln → c = b
    · have := H.one_twice thin hb hf hg ne lb only rich tf tg
      omega
    · push Not at only
      obtain ⟨c, hc, tc, cb⟩ := only
      have := H.both_twice hb hc hf hg cb.symm ne tc lb rich tf tg
      omega
  obtain ⟨l, rl, m, rm, lm⟩ : ∃ l, 2 ≤ (T.filter (ln · = l)).card ∧
      ∃ m, 2 ≤ (T.filter (ln · = m)).card ∧ l ≠ m := by
    by_contra! no
    have sum : T.card = ∑ l, (T.filter (ln · = l)).card :=
      card_eq_sum_card_fiberwise fun q _ => mem_univ _
    by_cases some : ∃ l, 2 ≤ (T.filter (ln · = l)).card
    · obtain ⟨l, hl⟩ := some
      have rest : ∑ m ∈ univ.erase l, (T.filter (ln · = m)).card ≤ (univ.erase l).card • 1 :=
        sum_le_card_nsmul _ _ _ fun m hm => by
          by_contra! h
          exact (mem_erase.mp hm).1 (no l hl m h).symm
      rw [card_erase_of_mem (mem_univ _), card_univ, H.size] at rest
      have := add_sum_erase univ (fun m => (T.filter (ln · = m)).card) (mem_univ l)
      have := thin l
      simp only [Nat.nsmul_eq_mul] at rest
      omega
    · push Not at some
      have : ∑ l, (T.filter (ln · = l)).card ≤ (univ : Finset L).card • 1 :=
        sum_le_card_nsmul _ _ _ fun m _ => by have := some m; omega
      rw [card_univ, H.size, Nat.nsmul_eq_mul] at this
      omega
  exact H.all_once once lm rl (le_antisymm (thin m) rm)

end Petals.Quarter.Frame
