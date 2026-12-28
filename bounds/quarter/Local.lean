import quarter.Chart

namespace Petals.Quarter
open Finset Four

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x : V} {D : ℕ}
variable {ln : Fin D → Finset V} {c : Fin D → V → Fin 5}

/-- The word of one point p on line l. -/
def solo (c : Fin D → V → Fin 5) (l : Fin D) (p : V) : Word D := fun j => if j = l then c l p else 0

section single
variable {l : Fin D} {p : V} (h : c l p ≠ 0)
include h

omit [DecidableEq V] in
theorem solo_ne {j : Fin D} : solo c l p j ≠ 0 ↔ j = l := by
  unfold solo; split_ifs with e <;> simp [e, h]

omit [DecidableEq V] in
theorem met_solo : met (solo c l p) = 1 := by
  rw [met, inner, filter_congr fun j _ => solo_ne h, filter_eq' univ l, ite_eq_left (mem_univ l),
    card_singleton]

omit [DecidableEq V] in
theorem common_solo (g : Word D) : common (solo c l p) g = if g l ≠ 0 then 1 else 0 := by
  have : (univ.filter fun j => solo c l p j ≠ 0 ∧ g j ≠ 0) = if g l ≠ 0 then {l} else ∅ := by
    ext j; rw [mem_filter, solo_ne h]
    split_ifs with e
    · simp only [mem_univ, true_and, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ e⟩⟩
    · simp only [mem_univ, true_and, notMem_empty, iff_false, not_and]
      rintro rfl; exact e
  rw [common, this]; split_ifs <;> simp

omit [DecidableEq V] in
theorem agree_solo (g : Word D) : agree (solo c l p) g = if g l = c l p then 1 else 0 := by
  have : (univ.filter fun j => solo c l p j ≠ 0 ∧ g j = solo c l p j) =
      if g l = c l p then {l} else ∅ := by
    ext j; rw [mem_filter, solo_ne h]
    split_ifs with e
    · simp only [mem_univ, true_and, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by subst h; simp [solo, e]⟩⟩
    · simp only [mem_univ, true_and, notMem_empty, iff_false, not_and]
      rintro rfl; simpa [solo] using e
  rw [agree, this]; split_ifs <;> simp

end single

theorem agree_comm (f g : Word D) : agree f g = agree g f :=
  congrArg card (filter_congr fun _ _ =>
    ⟨fun h => ⟨h.2 ▸ h.1, h.2.symm⟩, fun h => ⟨h.2 ▸ h.1, h.2.symm⟩⟩)

/-- The sets that avoid x and meet at least three lines. -/
def large (E : Finset (Finset V)) (x : V) (ln : Fin D → Finset V) (c : Fin D → V → Fin 5) :
    Finset (Finset V) :=
  E.filter fun f => x ∉ f ∧ 3 ≤ met (word ln c f)

/-- A set that avoids x and meets at most two lines, one of them l at the point p. -/
def Small (E : Finset (Finset V)) (x : V) (ln : Fin D → Finset V) (c : Fin D → V → Fin 5)
    (l : Fin D) (p : V) (e : Finset V) : Prop :=
  e ∈ E ∧ x ∉ e ∧ met (word ln c e) ≤ 2 ∧ p ∈ e ∧ p ∈ ln l

namespace Chart
variable (H : Chart E x ln c) (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E)
include H

include uniform lin in
theorem inside {f : Finset V} (hf : f ∈ E) (xf : x ∉ f) :
    met (word ln c f) + (f.filter fun y => ¬ ∃ l, y ∈ ln l).card = 5 := by
  rw [H.met_word lin hf xf, card_filter_add_card_filter_not, uniform f hf]

include uniform in
theorem four (l : Fin D) : (ln l).card = 4 := by
  have := uniform _ (H.arm l).2
  rw [card_insert_of_notMem (H.arm l).1] at this
  omega

include uniform lin free

/-- Behind a small set at p, the other points of the line are in at most five sets. -/
theorem small_degree (hD : 7 ≤ D) {l : Fin D} {p q : V} {e : Finset V}
    (he : Small E x ln c l p e) (hq : q ∈ ln l) (ne : q ≠ p) : degree E q ≤ 5 := by
  obtain ⟨he, xe, le, pe, pl⟩ := he
  by_contra! big
  have qe : q ∉ e := fun h => ne (H.unique lin he xe h pe hq pl)
  obtain ⟨g, hg, qg, gl, dis⟩ := lin.avoid (e := insert x (ln l)) (S := e.erase p) (x := q)
    (fun h => qe (mem_of_mem_erase h)) (by rw [card_erase_of_mem pe, uniform e he]; omega)
  have a := (H.arm l).2
  have qa : q ∈ insert x (ln l) := mem_insert_of_mem hq
  have xg := lin.excludes a hg gl qa (mem_insert_self _ _) qg fun h => (H.arm l).1 (h ▸ hq)
  have pg := lin.excludes a hg gl qa (mem_insert_of_mem pl) qg ne
  have el := (H.word_ne lin he xe).mpr ⟨p, pe, pl⟩
  have gl' := (H.word_ne lin hg xg).mpr ⟨q, qg, hq⟩
  have one : 1 ≤ common (word ln c e) (word ln c g) :=
    card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_univ l, el, gl'⟩⟩
  have := H.inside uniform lin hg xg
  obtain ⟨y, ye, yg⟩ := H.touch lin free he xe hg xg el gl' (by omega)
  exact disjoint_left.mp dis yg (mem_erase.mpr ⟨fun h => pg (h ▸ yg), ye⟩)

/-- Behind a small set at p, a set of five points on lines that meets l off p runs through the
other point of the small set. -/
theorem small_point (hD : 7 ≤ D) {l : Fin D} {p : V} {e : Finset V}
    (he : Small E x ln c l p e) : ∃ u, ∀ g ∈ E, x ∉ g → met (word ln c g) = 5 →
      word ln c g l ≠ 0 → word ln c g l ≠ c l p → u ∈ g ∧ u ∉ ln l ∧ ∃ m, u ∈ ln m := by
  obtain ⟨he, xe, le, pe, pl⟩ := he
  have el := (H.word_ne lin he xe).mpr ⟨p, pe, pl⟩
  have key {g : Finset V} (hg : g ∈ E) (xg : x ∉ g) (five : met (word ln c g) = 5)
      (gl : word ln c g l ≠ 0) (gp : word ln c g l ≠ c l p) :
      ∃ u ∈ e, u ≠ p ∧ u ∈ g ∧ u ∉ ln l ∧ ∃ m, u ∈ ln m := by
    have one : 1 ≤ common (word ln c e) (word ln c g) :=
      card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_univ l, el, gl⟩⟩
    obtain ⟨u, ue, ug⟩ := H.touch lin free he xe hg xg el gl (by omega)
    have ul : u ∉ ln l := fun h => by
      have : u = p := H.unique lin he xe ue pe h pl
      subst this
      exact gp (H.word_eq lin hg xg ug h)
    refine ⟨u, ue, fun h => ul (h ▸ pl), ug, ul, ?_⟩
    have := H.inside uniform lin hg xg
    have none : (g.filter fun y => ¬ ∃ l, y ∈ ln l) = ∅ := card_eq_zero.mp (by omega)
    by_contra no
    exact notMem_empty u (none ▸ mem_filter.mpr ⟨ug, no⟩)
  by_cases some : ∃ g ∈ E, x ∉ g ∧ met (word ln c g) = 5 ∧ word ln c g l ≠ 0 ∧
      word ln c g l ≠ c l p
  · obtain ⟨g, hg, xg, five, gl, gp⟩ := some
    obtain ⟨u, ue, up, -, -, um⟩ := key hg xg five gl gp
    refine ⟨u, fun h hh xh five' hl hp => ?_⟩
    obtain ⟨u', ue', up', uh, ul, um'⟩ := key hh xh five' hl hp
    have : u' = u := by
      by_contra ne
      rw [H.met_word lin he xe] at le
      have sub : ({p, u, u'} : Finset V) ⊆ e.filter fun y => ∃ l, y ∈ ln l := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨pe, l, pl⟩
        · exact mem_filter.mpr ⟨ue, um⟩
        · exact mem_filter.mpr ⟨ue', um'⟩
      have := card_le_card sub
      rw [card_eq_three.mpr ⟨p, u, u', up.symm, up'.symm, Ne.symm ne, rfl⟩] at this
      omega
    subst this
    exact ⟨uh, ul, um'⟩
  · exact ⟨p, fun g hg xg five gl gp => (some ⟨g, hg, xg, five, gl, gp⟩).elim⟩

/-- For a set of three points on lines, the sets forced to meet it outside use few of its lines. -/
theorem outside {ι : Type*} [DecidableEq ι] {f : Finset V} (hf : f ∈ E) (xf : x ∉ f)
    (three : met (word ln c f) = 3) {U : Finset (Finset V ⊕ ι)} {w : ι → Word D}
    {P : Finset V ⊕ ι → Prop} [DecidablePred P]
    (fam : ∀ j ∈ U, met (Sum.elim (word ln c) w j) ≠ 1 → ∃ g ∈ E, x ∉ g ∧ j = .inl g) :
    ∑ g ∈ U.filter (fun j => P j ∧ met (Sum.elim (word ln c) w j) ≠ 1 ∧
      forced D 3 (met (Sum.elim (word ln c) w j)) (common (word ln c f) (Sum.elim (word ln c) w j))
        (agree (word ln c f) (Sum.elim (word ln c) w j)) = true),
      common (word ln c f) (Sum.elim (word ln c) w g) ≤ 18 := by
  classical
  let lines (j : Finset V ⊕ ι) := univ.filter fun l =>
    word ln c f l ≠ 0 ∧ Sum.elim (word ln c) w j l ≠ 0
  change ∑ j ∈ _, (lines j).card ≤ 18
  rw [← card_sigma]
  have pick (a : (_ : Finset V ⊕ ι) × Fin D) : ∃ t : V × V, a ∈ Finset.sigma (U.filter (fun j =>
      P j ∧ met (Sum.elim (word ln c) w j) ≠ 1 ∧
      forced D 3 (met (Sum.elim (word ln c) w j)) (common (word ln c f) (Sum.elim (word ln c) w j))
        (agree (word ln c f) (Sum.elim (word ln c) w j)) = true)) lines →
      ∃ g ∈ E, x ∉ g ∧ a.1 = .inl g ∧ (t.1 ∈ f ∧ t.1 ∈ g ∧ ¬ ∃ l, t.1 ∈ ln l) ∧
        t.2 ∈ g ∧ t.2 ∈ ln a.2 ∧ t.2 ∉ f ∧ word ln c f a.2 ≠ 0 := by
    by_cases ha : a ∈ Finset.sigma (U.filter (fun j => P j ∧ met (Sum.elim (word ln c) w j) ≠ 1 ∧
      forced D 3 (met (Sum.elim (word ln c) w j)) (common (word ln c f) (Sum.elim (word ln c) w j))
        (agree (word ln c f) (Sum.elim (word ln c) w j)) = true)) lines
    · obtain ⟨j, l⟩ := a
      obtain ⟨hj, hl⟩ := mem_sigma.mp ha
      obtain ⟨hj, -, j1, fo⟩ := mem_filter.mp hj
      obtain ⟨g, hg, xg, rfl⟩ := fam j hj j1
      obtain ⟨fl, gl⟩ := (mem_filter.mp hl).2
      simp only [Sum.elim_inl] at fo gl
      have fo' := fo
      rw [← three] at fo
      obtain ⟨y, hy⟩ := H.outer_point lin free hf xf hg xg fo
      obtain ⟨u, ug, lu⟩ := (H.word_ne lin hg xg).mp gl
      refine ⟨(y, u), fun _ => ⟨g, hg, xg, rfl, hy, ug, lu, fun uf => ?_, fl⟩⟩
      have := (H.word_same lin hf xf hg xg).mpr ⟨u, uf, ug, lu⟩
      exact (card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_univ l, this⟩⟩).ne' (forced_iff.mp fo').1
    · exact ⟨(x, x), fun h => (ha h).elim⟩
  choose t ht using pick
  have two := H.inside uniform lin hf xf
  refine (card_le_card_of_injOn (t := (f.filter fun y => ¬ ∃ l, y ∈ ln l) ×ˢ
    ((inner (word ln c f)).biUnion fun l => (ln l).filter (· ∉ f))) t (fun a ha => ?_) ?_).trans ?_
  · obtain ⟨g, -, -, -, ⟨y1, -, y2⟩, -, u1, u2, u3⟩ := ht a ha
    exact mem_product.mpr ⟨mem_filter.mpr ⟨y1, y2⟩, mem_biUnion.mpr
      ⟨a.2, mem_filter.mpr ⟨mem_univ _, u3⟩, mem_filter.mpr ⟨u1, u2⟩⟩⟩
  · intro a ha b hb e
    obtain ⟨g, hg, -, ag, ⟨-, y1, y2⟩, u1, u2, -, -⟩ := ht a ha
    obtain ⟨h, hh, -, bh, ⟨-, z1, z2⟩, v1, v2, -, -⟩ := ht b hb
    rw [← e] at z1 v1 v2
    have lines : a.2 = b.2 := H.dis u2 v2
    have sets : g = h := by
      by_contra ne
      exact lin.excludes hg hh (Ne.symm ne) y1 u1 z1 (fun e => y2 ⟨a.2, e ▸ u2⟩) v1
    exact Sigma.ext (by rw [ag, bh, sets]) (heq_of_eq lines)
  · rw [card_product]
    have each : ((inner (word ln c f)).biUnion fun l => (ln l).filter (· ∉ f)).card ≤ 3 * 3 := by
      have e3 : (inner (word ln c f)).card = 3 := three
      refine (card_biUnion_le_card_mul _ _ 3 fun l hl => ?_).trans (by rw [e3])
      obtain ⟨y, yf, ly⟩ := (H.word_ne lin hf xf).mp (mem_filter.mp hl).2
      refine (card_le_card (t := (ln l).erase y) fun z hz => ?_).trans ?_
      · obtain ⟨hz, zf⟩ := mem_filter.mp hz
        exact mem_erase.mpr ⟨fun e => zf (e ▸ yf), hz⟩
      · rw [card_erase_of_mem ly, H.four uniform]
    have : (f.filter fun y => ¬ ∃ l, y ∈ ln l).card = 2 := by omega
    rw [this]; omega

/-- Sets of three or more lines, with one virtual word on each line that a small set meets,
form a family that obeys all rules. -/
theorem family (hD : 7 ≤ D) {B : Finset (Fin D)} {p : Fin D → V} {s : Fin D → Finset V}
    (hs : ∀ l ∈ B, Small E x ln c l (p l) (s l)) :
    Family D ((large E x ln c).disjSum B)
      (Sum.elim (word ln c) fun l => solo c l (p l)) := by
  classical
  have big {f : Finset V} (hf : f ∈ large E x ln c) :
      f ∈ E ∧ x ∉ f ∧ 3 ≤ met (word ln c f) := mem_filter.mp hf
  have nz {l : Fin D} (hl : l ∈ B) : c l (p l) ≠ 0 := H.nz (hs l hl).2.2.2.2
  have one {l : Fin D} (hl : l ∈ B) : met (solo c l (p l)) = 1 := met_solo (nz hl)
  have fam {i : Finset V ⊕ Fin D} (hi : i ∈ (large E x ln c).disjSum B)
      (h : met (Sum.elim (word ln c) (fun l => solo c l (p l)) i) ≠ 1) :
      ∃ f ∈ large E x ln c, i = .inl f := by
    rcases mem_disjSum.mp hi with ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩
    · exact ⟨f, hf, rfl⟩
    · exact (h (one hl)).elim
  have vir {i : Finset V ⊕ Fin D} (hi : i ∈ (large E x ln c).disjSum B)
      (h : met (Sum.elim (word ln c) (fun l => solo c l (p l)) i) = 1) :
      ∃ l ∈ B, i = .inr l := by
    rcases mem_disjSum.mp hi with ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩
    · have := (big hf).2.2; simp only [Sum.elim_inl] at h; omega
    · exact ⟨l, hl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases mem_disjSum.mp hi with ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩
    · obtain ⟨hf, xf, h3⟩ := big hf
      have := H.inside uniform lin hf xf
      simp only [Sum.elim_inl, size, Bool.or_eq_true, Nat.beq_eq]; omega
    · simp only [Sum.elim_inr, one hl]; rfl
  · intro i hi j hj ij
    rcases mem_disjSum.mp hi with ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩ <;>
    rcases mem_disjSum.mp hj with ⟨g, hg, rfl⟩ | ⟨m, hm, rfl⟩
    · obtain ⟨hf, xf, h3⟩ := big hf
      obtain ⟨hg, xg, h3'⟩ := big hg
      refine ⟨H.agree_le lin hf xf hg xg fun e => ij (congrArg _ e), ?_⟩
      simp only [Sum.elim_inl, pairRule]
      rw [show Nat.beq (met (word ln c f)) 1 = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega, Bool.cond_false]
      by_cases h : forced D (met (word ln c f)) (met (word ln c g))
        (common (word ln c f) (word ln c g)) (agree (word ln c f) (word ln c g)) = true
      · obtain ⟨y, yf, yg, no⟩ := H.outer_point lin free hf xf hg xg h
        have a := H.inside uniform lin hf xf
        have b := H.inside uniform lin hg xg
        have a' : 0 < (f.filter fun y => ¬ ∃ l, y ∈ ln l).card :=
          card_pos.mpr ⟨y, mem_filter.mpr ⟨yf, no⟩⟩
        have b' : 0 < (g.filter fun y => ¬ ∃ l, y ∈ ln l).card :=
          card_pos.mpr ⟨y, mem_filter.mpr ⟨yg, no⟩⟩
        have a5 : Nat.beq (met (word ln c f)) 5 = false := by
          rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
        have b5 : Nat.beq (met (word ln c g)) 5 = false := by
          rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
        simp [a5, b5]
      · simp [h]
    · simp only [Sum.elim_inl, Sum.elim_inr, one hm]
      rw [agree_comm, agree_solo (nz hm)]
      refine ⟨by split_ifs <;> omega, ?_⟩
      have := (big hf).2.2
      rw [pairRule, show Nat.beq (met (word ln c f)) 1 = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega]
      rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, one hl]
      rw [agree_solo (nz hl)]
      refine ⟨by split_ifs <;> omega, ?_⟩
      have := (big hg).2.2
      have e : Nat.beq (met (word ln c g)) 1 = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
      rw [pairRule, e]; rfl
    · have lm : l ≠ m := fun e => ij (congrArg _ e)
      have z : solo c m (p m) l = 0 := by
        by_contra h; exact lm ((solo_ne (nz hm)).mp h)
      simp only [Sum.elim_inr, one hl, one hm]
      rw [agree_solo (nz hl), common_solo (nz hl), z, ite_eq_right (nz hl).symm]
      exact ⟨by omega, by simp [pairRule]⟩
  · intro i hi j hj k hk ij jk ki i4 j1 k1 u v
    obtain ⟨f, hf, rfl⟩ := fam hi (by omega)
    obtain ⟨g, hg, rfl⟩ := fam hj j1
    obtain ⟨h, hh, rfl⟩ := fam hk k1
    obtain ⟨hf, xf, -⟩ := big hf
    obtain ⟨hg, xg, -⟩ := big hg
    obtain ⟨hh, xh, -⟩ := big hh
    simp only [Sum.elim_inl] at *
    rw [← i4] at u v
    obtain ⟨y, yf, yg, yo⟩ := H.outer_point lin free hf xf hg xg u
    obtain ⟨z, zf, zh, zo⟩ := H.outer_point lin free hf xf hh xh v
    have only := H.inside uniform lin hf xf
    have only : (f.filter fun y => ¬ ∃ l, y ∈ ln l).card ≤ 1 := by omega
    have yz : y = z := card_le_one.mp only y (mem_filter.mpr ⟨yf, yo⟩) z
      (mem_filter.mpr ⟨zf, zo⟩)
    subst yz
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun l _ hl => ?_)
    obtain ⟨w, wg, wh, lw⟩ := (H.word_same lin hg xg hh xh).mp hl
    exact lin.excludes hg hh (fun e => jk (congrArg _ e.symm)) yg wg zh
      (fun e => yo ⟨l, e ▸ lw⟩) wh
  · intro i hi j hj k hk ij jk ki i1 j5 k5 l il jl jp kl kp
    obtain ⟨m, hm, rfl⟩ := vir hi i1
    obtain ⟨g, hg, rfl⟩ := fam hj (by omega)
    obtain ⟨h, hh, rfl⟩ := fam hk (by omega)
    obtain ⟨hg, xg, -⟩ := big hg
    obtain ⟨hh, xh, -⟩ := big hh
    simp only [Sum.elim_inl, Sum.elim_inr] at *
    have lm := (solo_ne (nz hm)).mp il
    subst lm
    have e : solo c l (p l) l = c l (p l) := by simp [solo]
    rw [e] at jp kp
    obtain ⟨u, hu⟩ := H.small_point uniform lin free hD (hs l hm)
    obtain ⟨ug, ul, m, um⟩ := hu g hg xg j5 jl jp
    obtain ⟨uh, -, -⟩ := hu h hh xh k5 kl kp
    have gh : g ≠ h := fun e => jk (congrArg _ e)
    constructor
    · intro same
      obtain ⟨y, yg, yh, ly⟩ := (H.word_same lin hg xg hh xh).mp ⟨jl, same⟩
      exact lin.excludes hg hh gh.symm ug yg uh (fun e => ul (e ▸ ly)) yh
    · refine le_antisymm (H.agree_le lin hg xg hh xh gh) ?_
      exact card_pos.mpr ⟨m, mem_filter.mpr ⟨mem_univ m,
        (H.word_same lin hg xg hh xh).mpr ⟨u, ug, uh, um⟩⟩⟩
  · intro i hi i3
    obtain ⟨f, hf, rfl⟩ := fam hi (by omega)
    obtain ⟨hf, xf, -⟩ := big hf
    simp only [Sum.elim_inl] at i3 ⊢
    exact H.outside uniform lin free hf xf i3 fun j hj h => by
      obtain ⟨g, hg, rfl⟩ := fam hj h
      exact ⟨g, (big hg).1, (big hg).2.1, rfl⟩
  · intro i hi i1
    obtain ⟨l, hl, rfl⟩ := vir hi i1
    have small := hs l hl
    refine (card_le_card_of_injOn (t := ((ln l).erase (p l)).biUnion fun q =>
      (E.filter (q ∈ ·)).erase (insert x (ln l)))
      (Sum.elim id fun _ => ∅) (fun j hj => ?_) ?_).trans ?_
    · obtain ⟨hj, -, j1, s1, a0⟩ := mem_filter.mp hj
      obtain ⟨g, hg, rfl⟩ := fam hj j1
      obtain ⟨hg, xg, -⟩ := big hg
      simp only [Sum.elim_inl, Sum.elim_inr, common_solo (nz hl), agree_solo (nz hl)] at s1 a0
      have gl : word ln c g l ≠ 0 := fun h => by simp [h] at s1
      obtain ⟨q, qg, lq⟩ := (H.word_ne lin hg xg).mp gl
      have qp : q ≠ p l := fun h => by
        have := H.word_eq lin hg xg qg lq
        rw [h] at this; simp [this] at a0
      refine mem_biUnion.mpr ⟨q, mem_erase.mpr ⟨qp, lq⟩, mem_erase.mpr ⟨fun e => ?_,
        mem_filter.mpr ⟨hg, qg⟩⟩⟩
      exact xg ((show g = _ from e) ▸ mem_insert_self _ _)
    · intro j hj k hk e
      obtain ⟨g, -, rfl⟩ := fam (mem_filter.mp hj).1 (mem_filter.mp hj).2.2.1
      obtain ⟨h, -, rfl⟩ := fam (mem_filter.mp hk).1 (mem_filter.mp hk).2.2.1
      exact congrArg _ e
    · refine (card_biUnion_le_card_mul _ _ 4 fun q hq => ?_).trans ?_
      · obtain ⟨qp, lq⟩ := mem_erase.mp hq
        have := H.small_degree uniform lin free hD small lq qp
        have qa : q ∈ insert x (ln l) := mem_insert_of_mem lq
        rw [card_erase_of_mem (mem_filter.mpr ⟨(H.arm l).2, qa⟩)]
        change degree E q - 1 ≤ 4; omega
      · rw [card_erase_of_mem small.2.2.2.2, H.four uniform]

end Chart
end Petals.Quarter
