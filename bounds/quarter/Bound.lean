import quarter.Counts

namespace Petals.Quarter
open Finset

theorem every_spec {n : ℕ} {p : ℕ → Bool} (h : every n p = true) {k : ℕ} (hk : k < n) :
    p k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
    · exact ih h.2 h'
    · exact h.1

/-- The slices cover all pattern counts within the limits. -/
theorem leaf_of_triples {T : Table} {D : ℕ} (h : Triples T D)
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : ℕ}
    (all : c0+c1+c2+c3+c4+c5+c6+c7+c8+c9+c10+c11+c12+c13+c14 = D)
    (f : c1+c4+c5+c6+c7+c10+c11+c12+c13+c14 ≤ 5) (g : c2+c4+c5+c8+c9+c10+c11+c12+c13+c14 ≤ 5)
    (k : c3+c6+c7+c8+c9+c10+c11+c12+c13+c14 ≤ 5) (fg : c4+c10+c11 ≤ 1) (fk : c6+c10+c12 ≤ 1)
    (gk : c8+c10+c13 ≤ 1) :
    leaf T D c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 = true := by
  have e : c0 = D - (c1+c2+c3+c4+c5+c6+c7+c8+c9+c10+c11+c12+c13+c14) := by omega
  rw [e]
  have h := h c4 (by omega) c6 (by omega) c8 (by omega)
  have h := every_spec (k := c10) h (by omega)
  have h := every_spec (k := c11) h (by omega)
  have h := every_spec (k := c12) h (by omega)
  have h := every_spec (k := c13) h (by omega)
  have h := every_spec (k := c14) h (by omega)
  have h := every_spec (k := c5) h (by omega)
  have h := every_spec (k := c7) h (by omega)
  have h := every_spec (k := c9) h (by omega)
  have h := every_spec (k := c1) h (by omega)
  have h := every_spec (k := c2) h (by omega)
  exact every_spec (k := c3) h (by omega)

/-- A sum over all triples is at most its part with two equal entries, if the terms of three
different entries do not help. -/
theorem split {ι : Type*} [DecidableEq ι] (U : Finset ι) (F : ι → ι → ι → ℤ)
    (h3 : ∀ f ∈ U, ∀ g ∈ U, ∀ h ∈ U, f ≠ g → g ≠ h → h ≠ f → F f g h + F g h f + F h f g ≤ 0) :
    ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, F f g h ≤
      ∑ f ∈ U, ∑ g ∈ U, (F f f g + F f g f + F g f f) - 2 * ∑ f ∈ U, F f f f := by
  let Q (f g : ι) := F f f g + F f g f + F g f f
  have key : ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, (F f g h + F g h f + F h f g) ≤
      ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, ((if f = g then Q f h else 0) + (if g = h then Q g f else 0) +
        (if h = f then Q h g else 0) - if f = g then if g = h then 2 * Q f f else 0 else 0) := by
    refine sum_le_sum fun f hf => sum_le_sum fun g hg => sum_le_sum fun h hh => ?_
    by_cases a : f = g
    · subst a
      by_cases b : f = h
      · subst b; simp only [ite_true, Q]; linarith
      · simp only [ite_true, b, Ne.symm b, ite_false, Q]; linarith
    · by_cases b : g = h
      · subst b; simp only [ite_true, a, Ne.symm a, ite_false, Q]; linarith
      · by_cases c : h = f
        · subst c; simp only [ite_true, a, b, ite_false, Q]; linarith
        · simp only [a, b, c, ite_false]; linarith [h3 f hf g hg h hh a b c]
  have r1 : ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, F g h f = ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, F f g h := by
    rw [sum_comm]; exact sum_congr rfl fun g _ => sum_comm
  have r2 : ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, F h f g = ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, F f g h := by
    rw [sum_congr rfl fun f _ => sum_comm, sum_comm]
  have s1 : ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, (if f = g then Q f h else 0) = ∑ f ∈ U, ∑ g ∈ U, Q f g :=
    sum_congr rfl fun f hf => by rw [sum_comm]; simp [hf]
  have s2 : ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, (if g = h then Q g f else 0) = ∑ f ∈ U, ∑ g ∈ U, Q f g := by
    rw [sum_comm]
    exact sum_congr rfl fun g hg => sum_congr rfl fun f _ => by simp [hg]
  have s3 : ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, (if h = f then Q h g else 0) = ∑ f ∈ U, ∑ g ∈ U, Q f g :=
    sum_congr rfl fun f hf => sum_congr rfl fun g _ => by simp [hf]
  have s4 : ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, (if f = g then if g = h then 2 * Q f f else 0 else 0) =
      ∑ f ∈ U, 6 * F f f f :=
    sum_congr rfl fun f hf => by
      rw [sum_comm]; simp only [sum_ite_eq, hf, ite_true, Q]; ring
  simp only [sum_add_distrib, sum_sub_distrib] at key
  simp only [r1, r2, s1, s2, s3, s4, ← mul_sum] at key
  change _ ≤ ∑ f ∈ U, ∑ g ∈ U, Q f g - _
  linarith

variable {D : ℕ} {ι : Type*} [DecidableEq ι]

/-- What the bound uses about a family of words. Words of size one are the virtual ones. -/
structure Family (D : ℕ) (U : Finset ι) (w : ι → Word D) : Prop where
  size : ∀ f ∈ U, size (met (w f)) = true
  pair : ∀ f ∈ U, ∀ g ∈ U, f ≠ g → agree (w f) (w g) ≤ 1 ∧
    pairRule D (met (w f)) (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) = true
  four : ∀ f ∈ U, ∀ g ∈ U, ∀ h ∈ U, f ≠ g → g ≠ h → h ≠ f → met (w f) = 4 → met (w g) ≠ 1 →
    met (w h) ≠ 1 → forced D 4 (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) = true →
    forced D 4 (met (w h)) (common (w f) (w h)) (agree (w f) (w h)) = true →
    agree (w g) (w h) = 0
  virtual : ∀ v ∈ U, ∀ g ∈ U, ∀ h ∈ U, v ≠ g → g ≠ h → h ≠ v → met (w v) = 1 → met (w g) = 5 →
    met (w h) = 5 → ∀ l, w v l ≠ 0 → w g l ≠ 0 → w g l ≠ w v l → w h l ≠ 0 → w h l ≠ w v l →
    w h l ≠ w g l ∧ agree (w g) (w h) = 1
  outside : ∀ f ∈ U, met (w f) = 3 → ∑ g ∈ U.filter (fun g => g ≠ f ∧ met (w g) ≠ 1 ∧
    forced D 3 (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) = true),
      common (w f) (w g) ≤ 18
  line : ∀ v ∈ U, met (w v) = 1 → (U.filter fun g => g ≠ v ∧ met (w g) ≠ 1 ∧
    common (w v) (w g) = 1 ∧ agree (w v) (w g) = 0).card ≤ 12

/-- The number of words through the point of a virtual word. -/
def through (U : Finset ι) (w : ι → Word D) (v : ι) : ℕ :=
  (U.filter fun g => g ≠ v ∧ met (w g) ≠ 1 ∧ common (w v) (w g) = 1 ∧ agree (w v) (w g) = 1).card

/-- The number of words on the line of a virtual word but not through its point. -/
def beside (U : Finset ι) (w : ι → Word D) (v : ι) : ℕ :=
  (U.filter fun g => g ≠ v ∧ met (w g) ≠ 1 ∧ common (w v) (w g) = 1 ∧ agree (w v) (w g) = 0).card

/-- The value of a word: its size, or the net credit of a virtual word. -/
def value (C : Cert) (U : Finset ι) (w : ι → Word D) (f : ι) : ℤ :=
  if met (w f) = 1 then C.credit - C.scale * through U w f - C.share * beside U w f
  else C.scale * met (w f)

omit [DecidableEq ι] in
private theorem with_none {α : Type*} (F : α → α → ℤ) (o : α) (w : ι → α) (U : Finset ι) :
    ∑ a ∈ insertNone U, ∑ b ∈ insertNone U, F (a.elim o w) (b.elim o w) =
      F o o + ∑ g ∈ U, F o (w g) + (∑ g ∈ U, F (w g) o + ∑ g ∈ U, ∑ h ∈ U, F (w g) (w h)) := by
  simp only [sum_insertNone, Option.elim_none, Option.elim_some, sum_add_distrib]
  ring

namespace Family
variable {U : Finset ι} {w : ι → Word D} (H : Family D U w)
include H

theorem met_le {f : ι} (hf : f ∈ U) : met (w f) ≤ 5 := by
  have := H.size f hf
  simp only [Quarter.size, Bool.or_eq_true, Nat.beq_eq] at this
  omega

private theorem rule_ok {f g h : ι} (hf : f ∈ U) (hg : g ∈ U) (hh : h ∈ U) (fg : f ≠ g)
    (gh : g ≠ h) (hf' : h ≠ f) : 
    let c := tally fun l => cls (w f l) (w g l) (w h l)
    rule D (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11) (c 12) (c 13)
      (c 14) = true := by
  intro c
  obtain ⟨-, cf, cg, ch, sg, ag, sh, ah, agh⟩ := counts_three (w f) (w g) (w h)
  have e : rule D (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11) (c 12)
      (c 13) (c 14) = (Quarter.size (met (w f)) &&
      pairRule D (met (w f)) (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) &&
      (bif Nat.beq (met (w f)) 1 then !(Nat.beq (met (w g)) 5 && Nat.beq (met (w h)) 5) ||
        Nat.beq (c 13) 0 && (Nat.beq (c 14) 0 || Nat.beq (agree (w g) (w h)) 1)
      else !(Nat.beq (met (w f)) 4 &&
        forced D (met (w f)) (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) &&
        forced D (met (w f)) (met (w h)) (common (w f) (w h)) (agree (w f) (w h)) &&
        !Nat.beq (met (w g)) 1 && !Nat.beq (met (w h)) 1) || Nat.beq (agree (w g) (w h)) 0)) := by
    rw [cf, cg, ch, sg, ag, sh, ah, agh]; rfl
  rw [e, H.size f hf, (H.pair f hf g hg fg).2, Bool.true_and, Bool.true_and]
  by_cases one : met (w f) = 1
  · rw [Nat.beq_eq.mpr one, Bool.cond_true]
    by_cases five : met (w g) = 5 ∧ met (w h) = 5
    · have key := H.virtual f hf g hg h hh fg gh hf' one five.1 five.2
      have c13 : c 13 = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun l _ hl => by
        have : w f l ≠ 0 ∧ w g l ≠ 0 ∧ w g l ≠ w f l ∧ w h l ≠ 0 ∧ w h l ≠ w f l ∧ w h l = w g l := by
          change cls (w f l) (w g l) (w h l) = 13 at hl
          generalize w f l = x, w g l = y, w h l = z at hl
          revert x y z; decide +kernel
        exact (key l this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1).1 this.2.2.2.2.2)
      by_cases c14 : c 14 = 0
      · simp [c13, c14]
      · obtain ⟨l, hl⟩ := card_pos.mp (Nat.pos_of_ne_zero c14)
        have hl := (mem_filter.mp hl).2
        have : w f l ≠ 0 ∧ w g l ≠ 0 ∧ w g l ≠ w f l ∧ w h l ≠ 0 ∧ w h l ≠ w f l := by
          change cls (w f l) (w g l) (w h l) = 14 at hl
          generalize w f l = x, w g l = y, w h l = z at hl
          revert x y z; decide +kernel
        have := (key l this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2).2
        simp [c13, this]
    · have : (Nat.beq (met (w g)) 5 && Nat.beq (met (w h)) 5) = false := by
        rw [Bool.eq_false_iff]; simpa only [ne_eq, Bool.and_eq_true, Nat.beq_eq] using five
      rw [this]; rfl
  · rw [show Nat.beq (met (w f)) 1 = false by
      rw [Bool.eq_false_iff]; simpa only [ne_eq, Nat.beq_eq] using one, Bool.cond_false]
    by_contra no
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.and_eq_true, Nat.beq_eq,
      Bool.eq_false_iff, ne_eq] at no
    obtain ⟨no, z⟩ := no
    refine no fun ⟨⟨⟨⟨four, u⟩, v⟩, g1⟩, h1⟩ => ?_
    rw [four] at u v
    exact z (H.four f hf g hg h hh fg gh hf' four g1 h1 u v)

/-- Three different words add nothing positive. -/
private theorem triple {T : Table} (ok : Triples T D) {f g h : ι} (hf : f ∈ U) (hg : g ∈ U)
    (hh : h ∈ U) (fg : f ≠ g) (gh : g ≠ h) (hf' : h ≠ f) :
    at3 T (w f) (w g) (w h) + at3 T (w g) (w h) (w f) + at3 T (w h) (w f) (w g) ≤ 0 := by
  obtain ⟨all, cf, cg, ch, -, ag, -, ah, agh⟩ := counts_three (w f) (w g) (w h)
  have r1 := H.rule_ok hf hg hh fg gh hf'
  have r2 := H.rule_ok hg hh hf gh hf' fg
  have r3 := H.rule_ok hh hf hg hf' fg gh
  have t1 := tally_turn (w f) (w g) (w h)
  have t2 := tally_turn (w g) (w h) (w f)
  simp only [t1] at t2
  simp only [t1] at r2
  simp only [t2] at r3
  have key := leaf_of_triples ok all (cf ▸ H.met_le hf) (cg ▸ H.met_le hg) (ch ▸ H.met_le hh)
    (ag ▸ (H.pair f hf g hg fg).1) (ah ▸ (H.pair f hf h hh hf'.symm).1)
    (agh ▸ (H.pair g hg h hh gh).1)
  simp only [at3, t1, t2]
  unfold leaf at key
  rw [ite_eq_left r1] at key
  erw [ite_eq_left r2, ite_eq_left r3] at key
  exact of_decide_eq_true key

/-- Two different words add at most what they take from each other. -/
private theorem double {C : Cert} (ok : couples C D = true) {f g : ι} (hf : f ∈ U) (hg : g ∈ U)
    (fg : f ≠ g) :
    (at3 C.table (w f) (w f) (w g) + at3 C.table (w f) (w g) (w f) + at3 C.table (w g) (w f) (w f) +
      at3 C.table (fun _ => 0) (w f) (w g)) +
    (at3 C.table (w g) (w g) (w f) + at3 C.table (w g) (w f) (w g) + at3 C.table (w f) (w g) (w g) +
      at3 C.table (fun _ => 0) (w g) (w f)) ≤
    gain C D (met (w f)) (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) +
    gain C D (met (w g)) (met (w f)) (common (w g) (w f)) (agree (w g) (w f)) := by
  rw [at3_couple, at3_couple]
  obtain ⟨all, cf, cg, s1, s2, a1, a2⟩ := counts_two (w f) (w g)
  obtain ⟨all', cg', cf', -, -, a1', -⟩ := counts_two (w g) (w f)
  obtain ⟨le, r1⟩ := H.pair f hf g hg fg
  have r2 := (H.pair g hg f hf fg.symm).2
  have z1 := H.size f hf
  have z2 := H.size g hg
  have m1 := H.met_le hf
  have m2 := H.met_le hg
  have s1' := (counts_two (w g) (w f)).2.2.2.2.1
  generalize tally (fun l => cls 0 (w f l) (w g l)) = c at *
  generalize tally (fun l => cls 0 (w g l) (w f l)) = d at *
  have e8 : d 8 = c 8 := by omega
  have e9 : d 9 = c 9 := by omega
  have e2 : d 2 = c 3 := by omega
  have e3 : d 3 = c 2 := by omega
  have e0 : d 0 = c 0 := by omega
  have e0' : c 0 = D - (c 2 + c 3 + c 8 + c 9) := by omega
  have k := every_spec (k := c 2) ok (by omega)
  have k := every_spec (k := c 3) k (by omega)
  have k := every_spec (k := c 8) k (by omega)
  have k := every_spec (k := c 9) k (by omega)
  rw [cf, cg, s1, a1] at r1
  rw [cf, cg, s2, a2] at r2
  rw [cf] at z1
  rw [cg] at z2
  rw [r1, r2, z1, z2, Nat.ble_eq.mpr (show c 2 + c 3 + c 8 + c 9 ≤ D by omega)] at k
  have k := of_decide_eq_true k
  rw [e8, e9, e2, e3, e0, e0', cf, cg, s1, s2, a1, a2]
  exact k

private theorem alone {C : Cert} (ok : singles C D = true) {f : ι} (hf : f ∈ U) :
    at3 C.table (w f) (w f) (w f) + at3 C.table (fun _ => 0) (w f) (w f) +
      at3 C.table (fun _ => 0) (fun _ => 0) (w f) + at3 C.table (fun _ => 0) (w f) (fun _ => 0) ≤
      -cost C (met (w f)) := by
  have m1 := H.met_le hf
  have z1 := H.size f hf
  have key := every_spec (k := met (w f)) ok (by omega)
  rw [z1] at key
  have key := of_decide_eq_true key
  refine le_trans (le_of_eq ?_) key
  have size : met (w f) + (univ.filter (w f · = 0)).card = D := by
    have := card_filter_add_card_filter_not (s := univ) (fun l => w f l = 0)
    rw [card_univ, Fintype.card_fin, add_comm] at this
    exact this
  have fill (φ : Fin D → Fin 15) (j : Fin 15) (hj : j ≠ 0)
      (e : ∀ l, φ l = if w f l = 0 then 0 else j) :
      tally φ = fun i => if i = 0 then D - met (w f) else if i = j then met (w f) else 0 := by
    funext i
    have : tally φ i = (univ.filter fun l => (if w f l = 0 then 0 else j) = i).card :=
      congrArg card (filter_congr fun l _ => by rw [e l])
    rw [this]
    by_cases i0 : i = 0
    · subst i0
      rw [ite_eq_left rfl]
      refine Eq.trans (congrArg card (filter_congr fun l _ => ?_)) (Nat.eq_sub_of_add_eq' size)
      by_cases h : w f l = 0 <;> simp [h, hj]
    · rw [ite_eq_right i0]
      by_cases ij : i = j
      · rw [ite_eq_left ij, met, inner]
        exact congrArg card (filter_congr fun l _ => by
          by_cases h : w f l = 0 <;> simp [h, ij, hj.symm])
      · rw [ite_eq_right ij]
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun l _ => ?_)
        by_cases h : w f l = 0 <;> simp [h, Ne.symm i0, Ne.symm ij]
  have pat (F : Fin 5 → Fin 15) (j : Fin 15) (h : ∀ y, F y = if y = 0 then 0 else j) (l : Fin D) :
      F (w f l) = if w f l = 0 then 0 else j := h _
  simp only [at3, single]
  rw [fill _ 10 (by decide) (pat (fun y => cls y y y) 10 (by decide)),
    fill _ 8 (by decide) (pat (fun y => cls 0 y y) 8 (by decide)),
    fill _ 3 (by decide) (pat (fun y => cls 0 0 y) 3 (by decide)),
    fill _ 2 (by decide) (pat (fun y => cls 0 y 0) 2 (by decide))]
  rfl

private theorem spend {C : Cert} (hout : 0 ≤ C.outside) (hline : 0 ≤ C.line) {f : ι}
    (hf : f ∈ U) : ∑ g ∈ U.erase f,
      gain C D (met (w f)) (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) -
      cost C (met (w f)) ≤ -value C U w f := by
  by_cases one : met (w f) = 1
  · have e : ∑ g ∈ U.erase f,
        gain C D (met (w f)) (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) =
        C.scale * through U w f + (C.share + C.line) * beside U w f := by
      rw [through, beside, card_filter, card_filter]
      push_cast
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_erase_add U _ hf]
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, mul_zero, add_zero]
      refine sum_congr rfl fun g hg => ?_
      obtain ⟨gf, hg⟩ := mem_erase.mp hg
      have := (H.pair f hf g hg gf.symm).1
      simp only [gain, one, ite_true, gf, not_false_eq_true, true_and]
      by_cases a : met (w g) = 1
      · simp [a]
      by_cases b : common (w f) (w g) = 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with c | c <;> simp [a, b, c]
      · simp [b]
    have le : (beside U w f : ℤ) ≤ 12 := by exact_mod_cast H.line f hf one
    rw [e, cost, value, ite_eq_left one, ite_eq_left one]
    nlinarith
  · by_cases three : met (w f) = 3
    · have e : ∑ g ∈ U.erase f,
          gain C D (met (w f)) (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) =
          C.outside * (∑ g ∈ U.filter (fun g => g ≠ f ∧ met (w g) ≠ 1 ∧
            forced D 3 (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) = true),
            common (w f) (w g) : ℕ) := by
        rw [sum_filter]
        push_cast
        rw [mul_sum, ← sum_erase_add U _ hf]
        simp only [ne_eq, not_true_eq_false, false_and, ite_false, mul_zero, add_zero]
        refine sum_congr rfl fun g hg => ?_
        obtain ⟨gf, hg⟩ := mem_erase.mp hg
        simp only [gain, three, gf, not_false_eq_true, true_and, mul_ite, mul_zero]
        rfl
      have le := H.outside f hf three
      have le : ((∑ g ∈ U.filter (fun g => g ≠ f ∧ met (w g) ≠ 1 ∧
            forced D 3 (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) = true),
            common (w f) (w g) : ℕ) : ℤ) ≤ 18 := by exact_mod_cast le
      rw [e, cost, value, ite_eq_right one, ite_eq_right one, ite_eq_left three]
      nlinarith
    · have e : ∑ g ∈ U.erase f,
          gain C D (met (w f)) (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) = 0 :=
        sum_eq_zero fun g _ => by simp [gain, one, three]
      rw [e, cost, value, ite_eq_right one, ite_eq_right one, ite_eq_right three]
      linarith

/-- The bound on the total value of a family. -/
theorem bound {C : Cert} (h3 : Triples C.table D) (h2 : couples C D = true)
    (h1 : singles C D = true) (hout : 0 ≤ C.outside) (hline : 0 ≤ C.line) :
    ∑ f ∈ U, value C U w f ≤ top C D := by
  let K (f g h : ι) := at3 C.table (w f) (w g) (w h)
  let o : Word D := fun _ => 0
  let P (g h : ι) := at3 C.table o (w g) (w h)
  let Q (f g : ι) := K f f g + K f g f + K g f f
  have pos1 : 0 ≤ ∑ f ∈ U, ∑ g ∈ U, ∑ h ∈ U, K f g h :=
    sum_nonneg fun f _ => at3_nonneg C.table (w f) U w
  have pos2 : 0 ≤ at3 C.table o o o + ∑ g ∈ U, at3 C.table o o (w g) +
      (∑ g ∈ U, at3 C.table o (w g) o + ∑ g ∈ U, ∑ h ∈ U, P g h) := by
    have := at3_nonneg C.table o (insertNone U) fun i : Option ι => i.elim o w
    rwa [with_none] at this
  have base : at3 C.table o o o = top C D := by
    have : (tally fun l : Fin D => cls (o l) (o l) (o l)) = fun i => if i = 0 then D else 0 := by
      funext i
      by_cases h : i = 0
      · subst h; simp [tally, o, cls]
      · simp [tally, o, cls, Ne.symm h, h]
    simp only [at3, this]; rfl
  have s3 := split U K fun f hf g hg h hh fg gh hf' => H.triple h3 hf hg hh fg gh hf'
  have s2 : ∑ f ∈ U, ∑ g ∈ U, (Q f g + P f g) ≤ ∑ f ∈ U, (Q f f + P f f) + ∑ f ∈ U, ∑ g ∈ U.erase f,
      gain C D (met (w f)) (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) := by
    let B (f g : ι) := gain C D (met (w f)) (met (w g)) (common (w f) (w g)) (agree (w f) (w g))
    have two : ∑ f ∈ U, ∑ g ∈ U, ((Q f g + P f g) + (Q g f + P g f)) ≤
        ∑ f ∈ U, ∑ g ∈ U, (if f = g then 2 * (Q f f + P f f) else B f g + B g f) := by
      refine sum_le_sum fun f hf => sum_le_sum fun g hg => ?_
      by_cases e : f = g
      · subst e; rw [ite_eq_left rfl]; linarith
      · rw [ite_eq_right e]; exact H.double h2 hf hg e
    have off : ∑ f ∈ U, ∑ g ∈ U, (if f = g then 2 * (Q f f + P f f) else B f g + B g f) =
        2 * ∑ f ∈ U, (Q f f + P f f) + (∑ f ∈ U, ∑ g ∈ U.erase f, B f g +
          ∑ f ∈ U, ∑ g ∈ U.erase f, B g f) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun f hf => ?_
      rw [← add_sum_erase U _ hf, ite_eq_left rfl, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun g hg => ite_eq_right (mem_erase.mp hg).1.symm
    have flip : ∑ f ∈ U, ∑ g ∈ U.erase f, B g f = ∑ f ∈ U, ∑ g ∈ U.erase f, B f g :=
      sum_comm' fun f g => by simp only [mem_erase]; tauto
    have flip' : ∑ f ∈ U, ∑ g ∈ U, (Q g f + P g f) = ∑ f ∈ U, ∑ g ∈ U, (Q f g + P f g) := sum_comm
    have parts : ∑ f ∈ U, ∑ g ∈ U, ((Q f g + P f g) + (Q g f + P g f)) =
        ∑ f ∈ U, ∑ g ∈ U, (Q f g + P f g) + ∑ f ∈ U, ∑ g ∈ U, (Q g f + P g f) := by
      simp only [sum_add_distrib]
    rw [off, flip, parts, flip'] at two
    linarith
  have s1 : ∑ f ∈ U, (K f f f + P f f + at3 C.table o o (w f) + at3 C.table o (w f) o) +
      ∑ f ∈ U, ∑ g ∈ U.erase f,
        gain C D (met (w f)) (met (w g)) (common (w f) (w g)) (agree (w f) (w g)) ≤
      -∑ f ∈ U, value C U w f := by
    rw [← sum_add_distrib, ← sum_neg_distrib]
    refine sum_le_sum fun f hf => ?_
    have a := H.alone h1 hf
    have b := H.spend hout hline hf
    change K f f f + P f f + at3 C.table o o (w f) + at3 C.table o (w f) o ≤ _ at a
    linarith
  change _ ≤ ∑ f ∈ U, ∑ g ∈ U, Q f g - _ at s3
  have qq : ∑ f ∈ U, Q f f = 3 * ∑ f ∈ U, K f f f := by
    rw [mul_sum]; exact sum_congr rfl fun f _ => by simp only [Q]; ring
  simp only [sum_add_distrib] at s1 s2
  rw [base] at pos2
  linarith

end Family

end Petals.Quarter
