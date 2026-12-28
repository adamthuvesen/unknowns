import quarter.Local
import quarter.Reduction

namespace Petals.Quarter
open Finset Four

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x : V} {D : ℕ}
variable {ln : Fin D → Finset V} {c : Fin D → V → Fin 5}

theorem load_eq (b : ℤ) (L : Finset V) :
    load E b L = ∑ y ∈ L.filter (degree E · ≤ 5), ((degree E y : ℤ) - 5) +
      if (L.filter (¬ degree E · ≤ 5)).card = 0 then b
      else if (L.filter (¬ degree E · ≤ 5)).card = 1 then 0
      else ∑ y ∈ L.filter (¬ degree E · ≤ 5), ((min (degree E y) 8 : ℕ) - 5 : ℤ) := by
  have r : ∑ y ∈ L, rich (degree E y) = (L.filter (¬ degree E · ≤ 5)).card := by
    rw [card_filter]; push_cast
    exact sum_congr rfl fun y _ => by unfold rich; split_ifs <;> rfl
  have h : ∑ y ∈ L, high (degree E y) =
      ∑ y ∈ L.filter (¬ degree E · ≤ 5), ((min (degree E y) 8 : ℕ) - 5 : ℤ) := by
    rw [sum_filter]; exact sum_congr rfl fun y _ => by unfold high; split_ifs <;> rfl
  have l : ∑ y ∈ L, low (degree E y) =
      ∑ y ∈ L.filter (degree E · ≤ 5), ((degree E y : ℤ) - 5) := by rw [sum_filter]; rfl
  rw [load, combine, r, h, l]
  simp only [Nat.cast_eq_zero, Nat.cast_eq_one]

theorem load_le {b : ℤ} (hb : b ≤ 0) (L : Finset V) :
    load E b L ≤ ∑ y ∈ L, ((degree E y : ℤ) - 5) := by
  rw [load_eq, ← sum_filter_add_sum_filter_not L (degree E · ≤ 5)]
  refine add_le_add_right ?_ _
  have pos : 0 ≤ ∑ y ∈ L.filter (¬ degree E · ≤ 5), ((degree E y : ℤ) - 5) :=
    sum_nonneg fun y hy => by have := (mem_filter.mp hy).2; omega
  split_ifs
  · linarith
  · exact pos
  · exact sum_le_sum fun y _ => by have := min_le_left (degree E y) 8; omega

/-- The checks of a certificate, and the sizes of its numbers that the count on a line uses. -/
structure Fits (C : Cert) (D : ℕ) (b M : ℤ) : Prop where
  triples : Triples C.table D
  couples : couples C D = true
  singles : singles C D = true
  sizes : 0 < C.scale ∧ 0 ≤ C.outside ∧ 0 ≤ C.line ∧ 0 ≤ C.share ∧ C.share ≤ C.scale ∧ b ≤ 0 ∧
    C.scale * (16 + b) ≤ C.credit ∧ 4 * C.scale + 12 * C.share ≤ C.credit
  top : top C D < C.scale * (16 * D + M + 1)

namespace Chart
variable (H : Chart E x ln c) (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E)
include H

include lin in
/-- Sets through different points of a line are different. -/
theorem many {l : Fin D} {T : Finset V} (hT : T ⊆ ln l) {S : Finset (Finset V)}
    (hS : ∀ y ∈ T, ∀ g ∈ E, x ∉ g → y ∈ g → g ∈ S) :
    ∑ y ∈ T, ((degree E y : ℤ) - 1) ≤ S.card := by
  let A (y : V) := (E.filter (y ∈ ·)).erase (insert x (ln l))
  have facts {y : V} (hy : y ∈ ln l) {g : Finset V} (hg : g ∈ A y) : g ∈ E ∧ y ∈ g ∧ x ∉ g := by
    obtain ⟨ne, hg⟩ := mem_erase.mp hg
    obtain ⟨hg, yg⟩ := mem_filter.mp hg
    have ya : y ∈ insert x (ln l) := mem_insert_of_mem hy
    exact ⟨hg, yg, lin.excludes (H.arm l).2 hg ne ya (mem_insert_self _ _) yg
      fun e => (H.arm l).1 (e ▸ hy)⟩
  have each (y : V) (hy : y ∈ T) : (degree E y : ℤ) - 1 = (A y).card := by
    have ya : y ∈ insert x (ln l) := mem_insert_of_mem (hT hy)
    have ha : insert x (ln l) ∈ E.filter (y ∈ ·) := mem_filter.mpr ⟨(H.arm l).2, ya⟩
    have := card_erase_add_one ha
    change (A y).card + 1 = degree E y at this
    omega
  rw [sum_congr rfl each, ← Nat.cast_sum, ← card_biUnion]
  · refine Nat.cast_le.mpr (card_le_card fun g hg => ?_)
    obtain ⟨y, hy, hg⟩ := mem_biUnion.mp hg
    obtain ⟨hg, yg, xg⟩ := facts (hT hy) hg
    exact hS y hy g hg xg yg
  · intro y hy z hz ne
    refine disjoint_left.mpr fun g gy gz => ne ?_
    obtain ⟨hg, yg, xg⟩ := facts (hT hy) gy
    exact H.unique lin hg xg yg (facts (hT hz) gz).2.1 (hT hy) (hT hz)

include uniform lin free

/-- The certificate bounds the total load at a point. -/
theorem load_bound {C : Cert} {b M : ℤ} (hD : 7 ≤ D) (F : Fits C D b M) :
    ∑ l, load E b (ln l) ≤ M := by
  classical
  obtain ⟨sc, hout, hline, sh0, sh1, b0, b1, hi⟩ := F.sizes
  let B := univ.filter fun l => ∃ t : V × Finset V, Small E x ln c l t.1 t.2
  have pick (l : Fin D) : ∃ t : V × Finset V, l ∈ B → Small E x ln c l t.1 t.2 := by
    by_cases h : l ∈ B
    · obtain ⟨t, ht⟩ := (mem_filter.mp h).2; exact ⟨t, fun _ => ht⟩
    · exact ⟨(x, ∅), fun h' => (h h').elim⟩
  choose t ht using pick
  let p (l : Fin D) := (t l).1
  let w := Sum.elim (word ln c) fun l => solo c l (p l)
  let U := (large E x ln c).disjSum B
  have fam : Family D U w := H.family uniform lin free hD ht
  have key := fam.bound F.triples F.couples F.singles hout hline
  let on (l : Fin D) := (large E x ln c).filter fun f => word ln c f l ≠ 0
  have sizes : ∑ f ∈ large E x ln c, value C U w (.inl f) = ∑ l, C.scale * (on l).card := by
    have e (f) (hf : f ∈ large E x ln c) : value C U w (.inl f) =
        ∑ l, if word ln c f l ≠ 0 then C.scale else 0 := by
      have := (mem_filter.mp hf).2.2
      rw [value, ite_eq_right (show ¬ met (w (.inl f)) = 1 by change ¬ met (word ln c f) = 1; omega),
        ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rfl
    rw [sum_congr rfl e, sum_comm]
    exact sum_congr rfl fun l _ => by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  -- the count on one line
  have line (l : Fin D) : C.scale * (load E b (ln l) + 16) ≤
      C.scale * (on l).card + if l ∈ B then value C U w (.inr l) else 0 := by
    have four : ((ln l).card : ℤ) = 4 := by exact_mod_cast H.four uniform l
    by_cases bad : l ∈ B
    · have small := ht l bad
      have nz : c l (p l) ≠ 0 := H.nz small.2.2.2.2
      have sum_U (P : Finset V ⊕ Fin D → Prop) [DecidablePred P]
          (h : ∀ m ∈ B, ¬ P (.inr m)) : (U.filter P).card =
          ((large E x ln c).filter fun f => P (.inl f)).card := by
        rw [card_filter, sum_disjSum, card_filter,
          sum_eq_zero (s := B) fun m hm => ite_eq_right (h m hm), add_zero]
      have none (m) (hm : m ∈ B) : met (w (.inr m)) = 1 := met_solo (H.nz (ht m hm).2.2.2.2)
      have lar {f} (hf : f ∈ large E x ln c) : met (w (.inl f)) ≠ 1 := by
        have := (mem_filter.mp hf).2.2
        change met (word ln c f) ≠ 1; omega
      have thr : through U w (.inr l) = ((on l).filter fun f => word ln c f l = c l (p l)).card := by
        rw [through, sum_U _ fun m hm h => h.2.1 (none m hm), filter_filter]
        refine congrArg card (filter_congr fun f hf => ?_)
        change _ ∧ _ ∧ common (solo c l (p l)) (word ln c f) = 1 ∧
          agree (solo c l (p l)) (word ln c f) = 1 ↔ _
        rw [common_solo nz, agree_solo nz]
        have := lar hf
        by_cases a : word ln c f l = 0 <;> by_cases a' : word ln c f l = c l (p l) <;> simp [a, a', this]
      have bes : beside U w (.inr l) =
          ((on l).filter fun f => ¬ word ln c f l = c l (p l)).card := by
        rw [beside, sum_U _ fun m hm h => h.2.1 (none m hm), filter_filter]
        refine congrArg card (filter_congr fun f hf => ?_)
        change _ ∧ _ ∧ common (solo c l (p l)) (word ln c f) = 1 ∧
          agree (solo c l (p l)) (word ln c f) = 0 ↔ _
        rw [common_solo nz, agree_solo nz]
        have := lar hf
        by_cases a : word ln c f l = 0 <;> by_cases a' : word ln c f l = c l (p l) <;> simp [a, a', this]
      have parts := card_filter_add_card_filter_not (s := on l)
        fun f => word ln c f l = c l (p l)
      have most : beside U w (.inr l) ≤ 12 :=
        fam.line _ (mem_disjSum.mpr (.inr ⟨l, bad, rfl⟩)) (none l bad)
      rw [← thr, ← bes] at parts
      rw [ite_eq_left bad, value, ite_eq_left (none l bad), ← parts]
      have others {y : V} (hy : y ∈ ln l) (ne : y ≠ p l) : degree E y ≤ 5 :=
        H.small_degree uniform lin free hD small hy ne
      push_cast
      have bes0 : (0 : ℤ) ≤ beside U w (.inr l) := Nat.cast_nonneg _
      have bes12 : (beside U w (.inr l) : ℤ) ≤ 12 := by exact_mod_cast most
      by_cases rich : degree E (p l) ≤ 5
      · have all : ∀ y ∈ ln l, degree E y ≤ 5 := fun y hy => by
          by_cases e : y = p l
          · exact e ▸ rich
          · exact others hy e
        have le : load E b (ln l) ≤ b := by
          have no : (ln l).filter (¬ degree E · ≤ 5) = ∅ :=
            filter_false_of_mem fun y hy h => h (all y hy)
          rw [load_eq, no, card_empty, ite_eq_left rfl]
          have : ∑ y ∈ (ln l).filter (degree E · ≤ 5), ((degree E y : ℤ) - 5) ≤ 0 :=
            sum_nonpos fun y hy => by have := (mem_filter.mp hy).2; omega
          linarith
        nlinarith
      · have one : (ln l).filter (¬ degree E · ≤ 5) = {p l} := by
          ext y; simp only [mem_filter, mem_singleton]
          exact ⟨fun h => by_contra fun e => h.2 (others h.1 e),
            fun h => h ▸ ⟨small.2.2.2.2, rich⟩⟩
        have rest : (ln l).filter (degree E · ≤ 5) = (ln l).erase (p l) := by
          ext y; simp only [mem_filter, mem_erase]
          exact ⟨fun h => ⟨fun e => rich (e ▸ h.2), h.1⟩, fun h => ⟨h.2, others h.2 h.1⟩⟩
        have e : load E b (ln l) = ∑ y ∈ (ln l).erase (p l), ((degree E y : ℤ) - 1) - 12 := by
          rw [load_eq, one, card_singleton, ite_eq_right one_ne_zero, ite_eq_left rfl, rest, add_zero]
          have : (((ln l).erase (p l)).card : ℤ) = 3 := by
            rw [card_erase_of_mem small.2.2.2.2, H.four uniform]; rfl
          simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, this]; ring
        have le : ∑ y ∈ (ln l).erase (p l), ((degree E y : ℤ) - 1) ≤ beside U w (.inr l) := by
          rw [bes]
          refine H.many lin (erase_subset _ _) fun y hy g hg xg yg => ?_
          obtain ⟨ne, hy⟩ := mem_erase.mp hy
          have e := H.word_eq lin hg xg yg hy
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hg, xg, ?_⟩, ?_⟩, ?_⟩
          · by_contra h
            exact rich (H.small_degree uniform lin free hD
              (e := g) ⟨hg, xg, by omega, yg, hy⟩ small.2.2.2.2 ne.symm)
          · rw [e]; exact H.nz hy
          · rw [e]; exact fun h => ne (H.inj hy small.2.2.2.2 h)
        rw [e]
        nlinarith
    · rw [ite_eq_right bad, add_zero]
      have le : ∑ y ∈ ln l, ((degree E y : ℤ) - 1) ≤ (on l).card := by
        refine H.many lin (Subset.refl _) fun y hy g hg xg yg => ?_
        have hw := H.word_eq lin hg xg yg hy
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hg, xg, ?_⟩, by rw [hw]; exact H.nz hy⟩
        by_contra h
        exact bad (mem_filter.mpr ⟨mem_univ l, (y, g), hg, xg, Nat.le_of_not_lt h, yg, hy⟩)
      have := load_le (E := E) b0 (ln l)
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, four] at this le
      exact mul_le_mul_of_nonneg_left (by linarith) sc.le
  have total := sum_le_sum fun l (_ : l ∈ univ) => line l
  rw [sum_add_distrib, ← sizes, sum_ite_mem, univ_inter, ← mul_sum, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  rw [sum_disjSum] at key
  have := lt_of_mul_lt_mul_left ((total.trans key).trans_lt F.top) sc.le
  linarith

end Chart
end Petals.Quarter
