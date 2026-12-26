import crown.Petals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Petals
open Finset
variable {V : Type*} [DecidableEq V]
  {A W : Finset (Finset V)} {T : Finset V} {x : V} {f : Finset V} {r τ δ : ℝ}

/-- Count all members that meet f, including f itself if present and nonempty. -/
def touches (W : Finset (Finset V)) (f : Finset V) : Finset (Finset V) :=
  W.filter fun g => ¬ Disjoint g f

/-- Weak edges that meet e but miss f in the reduced system. -/
def misses (W : Finset (Finset V)) (e f : Finset V) : Finset (Finset V) :=
  W.filter fun g => Disjoint g f ∧ ¬ Disjoint g e

private theorem weak_incidence (U : Finset V) (E : Finset (Finset V)) :
    ∑ y ∈ U, (degree E y : ℝ) = ∑ g ∈ E, ((U ∩ g).card : ℝ) := by
  simp only [degree, ← sum_boole]
  rw [sum_comm]
  simp only [sum_boole, filter_mem_eq_inter]

/-- Over all e through x, each other point of T on g is counted at most once. -/
private theorem weak_point_count (lin : Linear A) (T g : Finset V) (x : V) :
    ∑ e ∈ A.filter (x ∈ ·), ((((T ∩ e).erase x) ∩ g).card : ℝ) ≤ (T ∩ g).card := by
  let U (e : Finset V) := ((T ∩ e).erase x) ∩ g
  have disj : (↑(A.filter (x ∈ ·)) : Set (Finset V)).PairwiseDisjoint U := by
    intro e he b hb ne
    obtain ⟨he,hxe⟩ := mem_filter.mp he
    obtain ⟨hb,hxb⟩ := mem_filter.mp hb
    refine disjoint_left.mpr fun y ye yb => ?_
    obtain ⟨hyx,hye⟩ := mem_erase.mp (mem_inter.mp ye).1
    have hyb := mem_of_mem_erase (mem_inter.mp yb).1
    exact lin.excludes he hb ne.symm hxe (mem_inter.mp hye).2 hxb hyx.symm (mem_inter.mp hyb).2
  have sub : (A.filter (x ∈ ·)).biUnion U ⊆ T ∩ g := by
    intro y hy
    obtain ⟨e, _, hye⟩ := mem_biUnion.mp hy
    obtain ⟨hy', hyg⟩ := mem_inter.mp hye
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_of_mem_erase hy')).1, hyg⟩
  have bound := card_le_card sub
  rw [card_biUnion disj] at bound
  exact_mod_cast bound

/-- On one edge, each exception accounts for at most a single incidence. -/
private theorem weak_split (lin : Linear (A ∪ W)) (disj : Disjoint A W)
    {e U : Finset V} (he : e ∈ A) (sub : U ⊆ e) (f : Finset V) :
    ∑ g ∈ W, ((U ∩ g).card : ℝ) ≤
      ((misses W e f).card : ℝ) + ∑ g ∈ touches W f, ((U ∩ g).card : ℝ) := by
  unfold misses touches
  rw [← sum_boole, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro g hg
  by_cases hm : Disjoint g f
  · rw [ite_eq_right (not_not.mpr hm), add_zero]
    by_cases hge : Disjoint g e
    · have h : Disjoint U g := hge.symm.mono_left sub
      simp [disjoint_iff_inter_eq_empty.mp h, hge]
    · rw [ite_eq_left ⟨hm, hge⟩]
      have ne : e ≠ g := fun eq => disjoint_left.mp disj he (eq.symm ▸ hg)
      have bound := lin e (mem_union_left _ he) g (mem_union_right _ hg) ne
      exact_mod_cast (card_le_card (inter_subset_inter sub (Subset.refl g))).trans bound
  · simp [hm]

/-- The local double count. The first term pays for at most r exceptions on
each edge through x. The second pays once per point of T on each weak edge
that meets f, even when it meets several edges through x. -/
theorem weak_local_count (hr : 0 ≤ r) (ht : 0 < τ) (hd : 0 ≤ δ)
    (lin : Linear (A ∪ W)) (disj : Disjoint A W)
    (hx : x ∈ T) (frequent : ∀ y ∈ T, τ*r/2 ≤ (degree W y : ℝ))
    (cap : (degree A x : ℝ) ≤ 2*r)
    (exceptions : ∀ e ∈ A, x ∈ e → ((misses W e f).card : ℝ) ≤ r)
    (neighbors : ((touches W f).card : ℝ) ≤ 2*r^2)
    (small : ∀ g ∈ W, ((T ∩ g).card : ℝ) ≤ δ*r/τ) :
    (τ*r/2) * (∑ e ∈ A.filter (x ∈ ·), (((T ∩ e).card : ℝ) - 1)) ≤
      2*r^2 + 2*δ*r^3/τ := by
  let B := A.filter (x ∈ ·)
  let U (e : Finset V) := (T ∩ e).erase x
  have linA : Linear A :=
    fun e he b hb => lin e (mem_union_left _ he) b (mem_union_left _ hb)
  rw [mul_sum]
  calc
    _ ≤ ∑ e ∈ B, (r + ∑ g ∈ touches W f, ((U e ∩ g).card : ℝ)) := by
      apply sum_le_sum
      intro e he
      obtain ⟨he,hxe⟩ := mem_filter.mp he
      have hxt := mem_inter.mpr ⟨hx, hxe⟩
      calc
        _ = ∑ _y ∈ U e, τ*r/2 := by
          unfold U
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem hxt, Nat.cast_sub (card_pos.mpr ⟨x,hxt⟩),
            Nat.cast_one, mul_comm (τ*r/2)]
        _ ≤ ∑ y ∈ U e, (degree W y : ℝ) :=
          sum_le_sum fun y hy => frequent y (mem_inter.mp (mem_of_mem_erase hy)).1
        _ ≤ _ := by
          rw [weak_incidence]
          have sub : U e ⊆ e := fun _ h => (mem_inter.mp (mem_of_mem_erase h)).2
          exact (weak_split lin disj he sub f).trans (add_le_add_left (exceptions e he hxe) _)
    _ ≤ 2*r*r + ((touches W f).card : ℝ) * (δ*r/τ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
      apply add_le_add (mul_le_mul_of_nonneg_right cap hr)
      rw [← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro g hg
      exact (weak_point_count linA T g x).trans (small g (mem_filter.mp hg).1)
    _ ≤ 2*r*r + 2*r^2 * (δ*r/τ) :=
      add_le_add_right (mul_le_mul_of_nonneg_right neighbors (by positivity)) _
    _ = _ := by ring

/-- Distinct points of the weak edge g account for disjoint parts of its
neighbourhood in A. This converts the weak adjacency threshold to a size bound. -/
theorem weak_trace_bound (hr : 0 < r) (ht : 0 < τ)
    (lin : Linear (A ∪ W)) (disj : Disjoint A W)
    (large : ∀ y ∈ T, τ*r ≤ (degree A y : ℝ))
    {g : Finset V} (hg : g ∈ W) (weak : ((touches A g).card : ℝ) ≤ δ*r^2) :
    ((T ∩ g).card : ℝ) ≤ δ*r/τ := by
  have count : ((T ∩ g).card : ℝ) * (τ*r) ≤ δ*r^2 := by
    calc
      _ = ∑ _y ∈ T ∩ g, τ*r := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ T ∩ g, (degree A y : ℝ) :=
        sum_le_sum fun y hy => large y (mem_inter.mp hy).1
      _ ≤ ((touches A g).card : ℝ) := by
        rw [weak_incidence]
        unfold touches
        rw [← sum_boole]
        apply sum_le_sum
        intro e he
        by_cases hit : Disjoint e g
        · have empty : Disjoint (T ∩ g) e := hit.symm.mono_left inter_subset_right
          simp [disjoint_iff_inter_eq_empty.mp empty, hit]
        rw [ite_eq_left hit]
        have ne : g ≠ e := fun eq => disjoint_left.mp disj he (eq ▸ hg)
        have bound := lin g (mem_union_right _ hg) e (mem_union_left _ he) ne
        have sub : T ∩ g ∩ e ⊆ g ∩ e := inter_subset_inter inter_subset_right (Subset.refl e)
        exact_mod_cast (card_le_card sub).trans bound
      _ ≤ _ := weak
  apply (le_div_iff₀ ht).mpr
  apply (mul_le_mul_iff_left₀ hr).mp
  rwa [mul_assoc, mul_assoc δ, ← sq]

/-- Every weak edge meeting f contributes at least one incidence at a point of f. -/
theorem touches_bound (hr : 0 ≤ r) (width : (f.card : ℝ) ≤ r)
    (cap : ∀ y ∈ f, (degree W y : ℝ) ≤ 2*r) :
    ((touches W f).card : ℝ) ≤ 2*r^2 := by
  calc
    _ ≤ ∑ y ∈ f, (degree W y : ℝ) := by
      rw [weak_incidence]
      unfold touches
      rw [← sum_boole]
      apply sum_le_sum
      intro g _
      split
      · rename_i h
        obtain ⟨y, hyg, hyf⟩ := not_disjoint_iff.mp h
        exact_mod_cast (show 1 ≤ (f ∩ g).card from card_pos.mpr ⟨y,mem_inter.mpr ⟨hyf,hyg⟩⟩)
      · exact Nat.cast_nonneg _
    _ ≤ (f.card : ℝ) * (2*r) := by rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ cap
    _ ≤ r * (2*r) := mul_le_mul_of_nonneg_right width (by positivity)
    _ = _ := by ring

/-- All reduced-system inputs except the bound on missed meetings follow
from the actual degrees, widths and the definition of a weak edge. -/
theorem weak_local (hr : 0 < r) (ht : 0 < τ) (hd : 0 ≤ δ)
    (lin : Linear (A ∪ W)) (disj : Disjoint A W)
    (width : ∀ g ∈ W, (g.card : ℝ) ≤ r)
    (cap : ∀ y : V, (degree (A ∪ W) y : ℝ) ≤ 2*r)
    (large : ∀ y ∈ T, τ*r ≤ (degree A y : ℝ))
    (frequent : ∀ y ∈ T, τ*r/2 ≤ (degree W y : ℝ))
    (weak : ∀ g ∈ W, ((touches A g).card : ℝ) ≤ δ*r^2)
    (hx : x ∈ T) (hf : f ∈ W)
    (exceptions : ∀ e ∈ A, x ∈ e → ((misses W e f).card : ℝ) ≤ r) :
    (τ*r/2) * (∑ e ∈ A.filter (x ∈ ·), (((T ∩ e).card : ℝ) - 1)) ≤
      2*r^2 + 2*δ*r^3/τ := by
  have restricted (B : Finset (Finset V)) (h : B ⊆ A ∪ W) (y : V) :
      (degree B y : ℝ) ≤ 2*r := by
    have sub : degree B y ≤ degree (A ∪ W) y := card_le_card (filter_subset_filter _ h)
    exact (Nat.cast_le.mpr sub).trans (cap y)
  exact weak_local_count hr.le ht hd lin disj hx frequent (restricted A subset_union_left x)
    exceptions (touches_bound hr.le (width f hf) fun y _ => restricted W subset_union_right y)
    (fun g hg => weak_trace_bound hr ht lin disj large hg (weak g hg))

/-- Summing the local inequality over x and restoring the diagonal gives
a bound on the second moment of the traces of A on T. -/
theorem weak_second_moment (hr : 0 < r) (ht : 0 < τ) (hd : 0 ≤ δ)
    (lin : Linear (A ∪ W)) (disj : Disjoint A W)
    (width : ∀ g ∈ W, (g.card : ℝ) ≤ r)
    (cap : ∀ y : V, (degree (A ∪ W) y : ℝ) ≤ 2*r)
    (large : ∀ y ∈ T, τ*r ≤ (degree A y : ℝ))
    (frequent : ∀ y ∈ T, τ*r/2 ≤ (degree W y : ℝ))
    (weak : ∀ g ∈ W, ((touches A g).card : ℝ) ≤ δ*r^2)
    (exceptions : ∀ e ∈ A, ∀ f ∈ W, ¬ Disjoint f e → ((misses W e f).card : ℝ) ≤ r) :
    ∑ e ∈ A, ((T ∩ e).card : ℝ)^2 ≤ (T.card : ℝ)*(2*r + 4*r/τ + 4*δ*r^2/τ^2) := by
  calc
    _ = ∑ x ∈ T, ∑ e ∈ A.filter (x ∈ ·), ((T ∩ e).card : ℝ) := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_ite_mem, sum_const, nsmul_eq_mul, sq]
    _ ≤ ∑ _x ∈ T, (2*r + 4*r/τ + 4*δ*r^2/τ^2) := by
      apply sum_le_sum
      intro x hx
      have pos : 0 < (degree W x : ℝ) := lt_of_lt_of_le (by positivity) (frequent x hx)
      have pos' : 0 < degree W x := by exact_mod_cast pos
      obtain ⟨f, hf⟩ := card_pos.mp pos'
      obtain ⟨hf, hxf⟩ := mem_filter.mp hf
      have row := weak_local hr ht hd lin disj width cap large frequent weak hx hf
        (fun e he hxe => exceptions e he f hf (not_disjoint_iff.mpr ⟨x, hxf, hxe⟩))
      have off : ∑ e ∈ A.filter (x ∈ ·), (((T ∩ e).card : ℝ)-1) ≤ 4*r/τ + 4*δ*r^2/τ^2 := by
        apply (mul_le_mul_iff_right₀ (show 0 < τ*r/2 by positivity)).mp
        exact row.trans_eq (by field_simp; ring)
      have diag : degree A x ≤ degree (A ∪ W) x :=
        card_le_card (filter_subset_filter _ subset_union_left)
      have bd : (degree A x : ℝ) ≤ 2*r := (Nat.cast_le.mpr diag).trans (cap x)
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at off
      unfold degree at bd
      linarith only [off, bd]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Quantitative bound on the exceptional points. Dividing by r² leaves
an error of order 1/r and a term linear in δ for fixed τ. -/
theorem weak_points (hr : 0 < r) (ht : 0 < τ) (hd : 0 ≤ δ)
    (lin : Linear (A ∪ W)) (disj : Disjoint A W)
    (width : ∀ g ∈ W, (g.card : ℝ) ≤ r)
    (cap : ∀ y : V, (degree (A ∪ W) y : ℝ) ≤ 2*r)
    (large : ∀ y ∈ T, τ*r ≤ (degree A y : ℝ))
    (frequent : ∀ y ∈ T, τ*r/2 ≤ (degree W y : ℝ))
    (weak : ∀ g ∈ W, ((touches A g).card : ℝ) ≤ δ*r^2)
    (exceptions : ∀ e ∈ A, ∀ f ∈ W, ¬ Disjoint f e → ((misses W e f).card : ℝ) ≤ r)
    (size : (A.card : ℝ) ≤ 2*r^2) :
    (T.card : ℝ) ≤ 4*r/τ^2 + 8*r/τ^3 + 8*δ*r^2/τ^4 := by
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  have pos : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr h
  have first : (T.card : ℝ)*(τ*r) ≤ ∑ e ∈ A, ((T ∩ e).card : ℝ) := by
    rw [← weak_incidence, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum large
  have second := weak_second_moment hr ht hd lin disj width cap large frequent weak exceptions
  apply (mul_le_mul_iff_right₀ (show 0 < (T.card : ℝ)*(τ*r)^2 by positivity)).mp
  calc
    _ = ((T.card : ℝ)*(τ*r))^2 := by ring
    _ ≤ (∑ e ∈ A, ((T ∩ e).card : ℝ))^2 := pow_le_pow_left₀ (by positivity) first 2
    _ ≤ (A.card : ℝ) * (∑ e ∈ A, ((T ∩ e).card : ℝ)^2) := by
      simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun e => ((T ∩ e).card : ℝ))
    _ ≤ 2*r^2 * ((T.card : ℝ)*(2*r + 4*r/τ + 4*δ*r^2/τ^2)) :=
      mul_le_mul size second (by positivity) (by positivity)
    _ = _ := by field_simp; ring

/-- O records each surviving edge before the high vertices H were erased.
All assumptions here refer to the original system, except the identity
of the reduced edges after erasure. -/
structure Erasure (E : Finset (Finset V)) (O : Finset V → Finset V) (H : Finset V) : Prop where
  erase : ∀ e ∈ E, O e \ H = e
  one : ∀ e ∈ E, (O e ∩ H).card ≤ 1
  linear : Linear (E.image O)
  free : CrownFree (E.image O)

namespace Erasure
variable {E : Finset (Finset V)} {O : Finset V → Finset V} {H e g : Finset V}
  (sys : Erasure E O H)

include sys

theorem kept (he : e ∈ E) {v : V} (hv : v ∈ e) : v ∈ O e ∧ v ∉ H :=
  mem_sdiff.mp ((sys.erase e he).symm ▸ hv : v ∈ O e \ H)

theorem distinct (he : e ∈ E) (hf : f ∈ E) (ne : e ≠ f) : O e ≠ O f := by
  intro eq
  apply ne
  exact (sys.erase e he).symm.trans ((congrArg (· \ H) eq).trans (sys.erase f hf))

theorem reduced_linear : Linear E := by
  intro a ha b hb ne
  have sub : a ∩ b ⊆ O a ∩ O b := by
    intro v hv
    obtain ⟨hva,hvb⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(sys.kept ha hva).1, (sys.kept hb hvb).1⟩
  exact (card_le_card sub).trans
    (sys.linear _ (mem_image_of_mem O ha) _ (mem_image_of_mem O hb) (sys.distinct ha hb ne))

theorem lift_meeting (he : e ∈ E) (hf : f ∈ E) (hit : ¬ Disjoint e f) :
    ¬ Disjoint (O e) (O f) := by
  obtain ⟨v,hve,hvf⟩ := not_disjoint_iff.mp hit
  exact not_disjoint_iff.mpr ⟨v,(sys.kept he hve).1,(sys.kept hf hvf).1⟩

omit sys in
/-- Meetings with f that disappear after erasure, among edges meeting e. -/
def lost (B : Finset (Finset V)) (O : Finset V → Finset V)
    (e f : Finset V) : Finset (Finset V) :=
  (misses B e f).filter fun g => ¬ Disjoint (O g) (O f)

private theorem erased_meeting (hf : f ∈ E) (hg : g ∈ E)
    (miss : Disjoint g f) (hit : ¬ Disjoint (O g) (O f)) :
    ∃ p ∈ O f ∩ H, p ∈ O g := by
  obtain ⟨p,hpg,hpf⟩ := not_disjoint_iff.mp hit
  have hp : p ∈ H := by
    by_contra no
    have pg : p ∈ g := by rw [← sys.erase g hg]; exact mem_sdiff.mpr ⟨hpg,no⟩
    have pf : p ∈ f := by rw [← sys.erase f hf]; exact mem_sdiff.mpr ⟨hpf,no⟩
    exact disjoint_left.mp miss pg pf
  exact ⟨p,mem_inter.mpr ⟨hpf,hp⟩,hpg⟩

/-- All lost neighbours share the single erased point of f. Each meets e
at a retained point, which cannot occur on a second lost neighbour. -/
theorem lost_bound {B : Finset (Finset V)} (sub : B ⊆ E) (hf : f ∈ E) :
    (lost B O e f).card ≤ e.card := by
  let L := lost B O e f
  have data {a : Finset V} (ha : a ∈ L) :
      a ∈ E ∧ (∃ p ∈ O f ∩ H, p ∈ O a) ∧ ¬ Disjoint a e := by
    obtain ⟨hm,hit⟩ := mem_filter.mp ha
    obtain ⟨ha',miss,meets⟩ := mem_filter.mp hm
    exact ⟨sub ha', sys.erased_meeting hf (sub ha') miss hit, meets⟩
  rcases L.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · change L.card ≤ e.card
    simp [h]
  obtain ⟨v,hva,_⟩ := not_disjoint_iff.mp (data ha).2.2
  have pick (b : Finset V) : ∃ y, b ∈ L → y ∈ b ∧ y ∈ e := by
    by_cases hb : b ∈ L
    · obtain ⟨y,hy⟩ := not_disjoint_iff.mp (data hb).2.2
      exact ⟨y,fun _ => hy⟩
    · exact ⟨v,fun h => (hb h).elim⟩
  choose y hy using pick
  apply card_le_card_of_injOn y (fun b hb => (hy b hb).2)
  intro b hb c hc eq
  obtain ⟨hb',⟨p,hp,hpb⟩,_⟩ := data hb
  obtain ⟨hc',⟨q,hq,hqc⟩,_⟩ := data hc
  have same := card_le_one_iff.mp (sys.one f hf) hp hq
  subst q
  by_contra ne
  have keptB := sys.kept hb' (hy b hb).1
  have keptC := sys.kept hc' (hy c hc).1
  have different : p ≠ y b := fun h => keptB.2 (h ▸ (mem_inter.mp hp).2)
  exact sys.linear.excludes (mem_image_of_mem O hb') (mem_image_of_mem O hc')
    (sys.distinct hc' hb' (Ne.symm ne)) hpb keptB.1 hqc different (eq.symm ▸ keptC.1)

/-- If two weak neighbours of e missed each other in the original system,
the absence of a crown would force all cluster neighbours of e to meet
one of them there. The weak thresholds and lost meetings cannot cover them. -/
theorem forced_meeting (sub : A ⊆ E) (he : e ∈ E) (hf : f ∈ E) (hg : g ∈ E)
    (hfe : f ≠ e) (hge : g ≠ e) (hitf : ¬ Disjoint f e) (hitg : ¬ Disjoint g e)
    (width : (e.card : ℝ) ≤ r)
    (dense : 2*δ*r^2 + 2*r < ((touches A e).card : ℝ))
    (wf : ((touches A f).card : ℝ) ≤ δ*r^2)
    (wg : ((touches A g).card : ℝ) ≤ δ*r^2) :
    ¬ Disjoint (O g) (O f) := by
  intro disj
  let cover (b : Finset V) := touches A b ∪ lost A O e b
  have bound {b : Finset V} (hb : b ∈ E) (weak : ((touches A b).card : ℝ) ≤ δ*r^2) :
      ((cover b).card : ℝ) ≤ δ*r^2 + r := by
    have lostCap := sys.lost_bound (e := e) sub hb
    exact (Nat.cast_le.mpr (card_union_le _ _)).trans (by
      rw [Nat.cast_add]; exact add_le_add weak ((Nat.cast_le.mpr lostCap).trans width))
  have subset : touches A e ⊆ cover f ∪ cover g := by
    intro b hb
    obtain ⟨hb',hbe⟩ := mem_filter.mp hb
    have coverHit (a : Finset V) (hit : ¬ Disjoint (O b) (O a)) : b ∈ cover a := by
      by_cases miss : Disjoint b a
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb',miss,hbe⟩,hit⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hb',miss⟩)
    by_cases h : b = e
    · subst b
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb', fun d => hitf d.symm⟩))
    by_cases bf : Disjoint (O b) (O f)
    · refine mem_union_right _ (coverHit g fun bg => ?_)
      exact sys.free _ (mem_image_of_mem O he) _ (mem_image_of_mem O (sub hb'))
        _ (mem_image_of_mem O hg) _ (mem_image_of_mem O hf)
        (sys.distinct (sub hb') he h) (sys.distinct hg he hge) (sys.distinct hf he hfe)
        (sys.lift_meeting (sub hb') he hbe) (sys.lift_meeting hg he hitg)
        (sys.lift_meeting hf he hitf) bg bf disj
    · exact mem_union_left _ (coverHit f bf)
  apply dense.not_ge
  have count := (card_le_card subset).trans (card_union_le _ _)
  have both := add_le_add (bound hf wf) (bound hg wg)
  exact (Nat.cast_le.mpr count).trans (by rw [Nat.cast_add]; exact both.trans_eq (by ring))

end Erasure

variable {O : Finset V → Finset V} {H : Finset V}

/-- No missed-meeting hypothesis is needed when the reduced edges come from
the original crown-free system by erasing at most one vertex per edge. -/
theorem weak_points_of_erasure (hr : 0 < r) (ht : 0 < τ) (hd : 0 ≤ δ)
    (sys : Erasure (A ∪ W) O H) (disj : Disjoint A W)
    (width : ∀ g ∈ A ∪ W, (g.card : ℝ) ≤ r)
    (cap : ∀ y : V, (degree (A ∪ W) y : ℝ) ≤ 2*r)
    (large : ∀ y ∈ T, τ*r ≤ (degree A y : ℝ))
    (frequent : ∀ y ∈ T, τ*r/2 ≤ (degree W y : ℝ))
    (weak : ∀ g ∈ W, ((touches A g).card : ℝ) ≤ δ*r^2)
    (dense : ∀ e ∈ A, 2*δ*r^2 + 2*r < ((touches A e).card : ℝ))
    (size : (A.card : ℝ) ≤ 2*r^2) :
    (T.card : ℝ) ≤ 4*r/τ^2 + 8*r/τ^3 + 8*δ*r^2/τ^4 := by
  refine weak_points hr ht hd sys.reduced_linear disj
    (fun g hg => width g (mem_union_right _ hg)) cap large frequent weak ?_ size
  intro e he f hf hitf
  have he' : e ∈ A ∪ W := mem_union_left _ he
  have hf' : f ∈ A ∪ W := mem_union_right _ hf
  have sub : misses W e f ⊆ Erasure.lost W O e f := by
    intro g hg
    obtain ⟨hg',_,hitg⟩ := mem_filter.mp hg
    have ne {a : Finset V} (ha : a ∈ W) : a ≠ e :=
      fun h => disjoint_left.mp disj he (h ▸ ha)
    exact mem_filter.mpr ⟨hg, sys.forced_meeting subset_union_left he' hf' (mem_union_right _ hg')
      (ne hf) (ne hg') hitf hitg (width e he') (dense e he) (weak f hf) (weak g hg')⟩
  exact (Nat.cast_le.mpr ((card_le_card sub).trans
    (sys.lost_bound subset_union_right hf'))).trans (width e he')

end Petals
