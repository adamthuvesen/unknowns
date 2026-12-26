import crown.Weak

namespace Petals
open Finset

variable {E : Type*} {N O : E → E → Prop} [DecidableRel N] [DecidableRel O]
  {S : Finset E} {r ε : ℝ}

/-- The identifiers are edges. N is reduced adjacency (excluding the diagonal).
O is intersection before erasure (including the diagonal). -/
def DenseCluster (N : E → E → Prop) [DecidableRel N] (S A : Finset E) (r ε : ℝ) : Prop :=
  (∃ e ∈ S, A ⊆ S.filter (N e)) ∧
  ε^2/2*r^2 ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ 2*r^2 ∧
  ∀ f ∈ A, (1-2*ε)*A.card ≤ ((A.filter (N f)).card : ℝ)

private theorem row_bound {A : Finset E} {f : E} {d : ℝ}
    (loss : ((A.filter fun g => O f g ∧ ¬ N f g).card : ℝ) ≤ r+1)
    (miss : ((A.filter fun g => ¬ O f g).card : ℝ) ≤ d) :
    (A.card : ℝ) ≤ ((A.filter (N f)).card : ℝ) + (r+1) + d := by
  classical
  have sub : A.filter (fun g => ¬ N f g) ⊆
      (A.filter fun g => O f g ∧ ¬ N f g) ∪ (A.filter fun g => ¬ O f g) := by
    intro g hg
    obtain ⟨ha, hn⟩ := mem_filter.mp hg
    by_cases h : O f g
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h,hn⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
  have bound : ((A.filter fun g => ¬ N f g).card : ℝ) ≤
      ((A.filter fun g => O f g ∧ ¬ N f g).card : ℝ) +
      ((A.filter fun g => ¬ O f g).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have split : ((A.filter (N f)).card : ℝ) +
      ((A.filter fun g => ¬ N f g).card : ℝ) = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (N f)
  linarith only [bound, split, loss, miss]

/-- Inside any remaining neighbourhood, take either a large original clique
of non-neighbours, or the whole neighbourhood when each row misses little. -/
private theorem cluster_step (hr : 0 < r) (he : 0 < ε) (small : ε ≤ 1)
    (scale : r+1 ≤ ε*(ε^2/2*r^2))
    {e : E} (heS : e ∈ S) {B : Finset E} (sub : B ⊆ S.filter (N e))
    (big : ε*r^2 ≤ (B.card : ℝ)) (cap : (B.card : ℝ) ≤ 2*r^2)
    (claw : ∀ f ∈ B, ∀ g ∈ B, ∀ h ∈ B, ¬ O f g → ¬ O f h → O g h)
    (loss : ∀ f ∈ B, ((B.filter fun g => O f g ∧ ¬ N f g).card : ℝ) ≤ r+1) :
    ∃ A ⊆ B, DenseCluster N S A r ε := by
  have threshold : ε^2/2*r^2 ≤ ε*r^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  by_cases large : ∃ f ∈ B, ε^2/2*r^2 ≤ ((B.filter fun g => ¬ O f g).card : ℝ)
  · obtain ⟨f, hf, hsize⟩ := large
    let A := B.filter fun g => ¬ O f g
    have hab : A ⊆ B := filter_subset _ _
    refine ⟨A, hab, ⟨e, heS, hab.trans sub⟩, hsize,
      (Nat.cast_le.mpr (card_le_card hab)).trans cap, ?_⟩
    intro g hg
    have hmiss : A.filter (fun h => ¬ O g h) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro h hh
      obtain ⟨ha, hn⟩ := mem_filter.mp hh
      exact hn (claw f hf g (hab hg) h (hab ha) (mem_filter.mp hg).2 (mem_filter.mp ha).2)
    have hl := (Nat.cast_le.mpr (card_le_card (filter_subset_filter
      (fun h => O g h ∧ ¬ N g h) hab))).trans (loss g (hab hg))
    have row := row_bound (d := 0) hl (by simp [hmiss])
    have cost : r+1 ≤ ε*(A.card : ℝ) :=
      scale.trans (mul_le_mul_of_nonneg_left hsize he.le)
    linarith only [cost, row, hr]
  · refine ⟨B, Subset.refl _, ⟨e, heS, sub⟩, threshold.trans big, cap, ?_⟩
    intro f hf
    have hm : ((B.filter fun g => ¬ O f g).card : ℝ) ≤ ε^2/2*r^2 :=
      le_of_not_ge fun h => large ⟨f,hf,h⟩
    have row := row_bound (loss f hf) hm
    have cost := scale.trans (mul_le_mul_of_nonneg_left (threshold.trans big) he.le)
    linarith only [cost, row, mul_le_mul_of_nonneg_left big he.le, sq_nonneg (ε*r)]

variable [DecidableEq E]

/-- At each step the centre need only lie in the initial family S. The
remaining edges D are the disjoint union of the clusters and the residual. -/
def ClusterPartition (N : E → E → Prop) [DecidableRel N] (S D : Finset E)
    (J : Finset (Finset E)) (R : Finset E) (r ε : ℝ) : Prop :=
  (J : Set (Finset E)).PairwiseDisjoint id ∧ Disjoint (J.biUnion id) R ∧
  J.biUnion id ∪ R = D ∧ (∀ A ∈ J, DenseCluster N S A r ε) ∧
  ∀ e ∈ R, ((R.filter (N e)).card : ℝ) < ε*r^2

/-- All input conditions refer to the full family. The loss bound includes
the possible diagonal entry as well as at most r erased intersections. -/
theorem cluster_partition (hr : 0 < r) (he : 0 < ε) (small : ε ≤ 1)
    (scale : r+1 ≤ ε*(ε^2/2*r^2))
    (cap : ∀ e ∈ S, ((S.filter (N e)).card : ℝ) ≤ 2*r^2)
    (claw : ∀ e ∈ S, ∀ f ∈ S.filter (N e), ∀ g ∈ S.filter (N e),
      ∀ h ∈ S.filter (N e), ¬ O f g → ¬ O f h → O g h)
    (loss : ∀ e ∈ S, ∀ f ∈ S.filter (N e),
      (((S.filter (N e)).filter fun g => O f g ∧ ¬ N f g).card : ℝ) ≤ r+1) :
    ∃ J R, ClusterPartition N S S J R r ε := by
  suffices greedy : ∀ D ⊆ S, ∃ J R, ClusterPartition N S D J R r ε from
    greedy S (Subset.refl _)
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro ds
    by_cases large : ∃ e ∈ D, ε*r^2 ≤ ((D.filter (N e)).card : ℝ)
    · obtain ⟨e, ed, big⟩ := large
      have es := ds ed
      have sub := filter_subset_filter (N e) ds
      obtain ⟨A, ab, dense⟩ := cluster_step hr he small scale es sub big
        ((Nat.cast_le.mpr (card_le_card sub)).trans (cap e es))
        (O := O) (fun f hf g hg h hh => claw e es f (sub hf) g (sub hg) h (sub hh))
        (fun f hf => (Nat.cast_le.mpr (card_le_card (filter_subset_filter
          (fun g => O f g ∧ ¬ N f g) sub))).trans (loss e es f (sub hf)))
      have ad := ab.trans (filter_subset _ _)
      have pos : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) dense.2.1
      have ane : A.Nonempty := card_pos.mp (by exact_mod_cast pos)
      obtain ⟨J, R, pair, apart, cover, good, low⟩ :=
        ih (D \ A) (sdiff_ssubset ad ane) (sdiff_subset.trans ds)
      have avoid : Disjoint A (J.biUnion id ∪ R) := by
        rw [cover]
        exact disjoint_sdiff_self_right
      obtain ⟨aj, ar⟩ := disjoint_union_right.mp avoid
      have each (B : Finset E) (hb : B ∈ J) : Disjoint A B :=
        aj.mono_right (show B ⊆ J.biUnion id from fun x hx => mem_biUnion.mpr ⟨B,hb,hx⟩)
      refine ⟨insert A J, R, ?_, ?_, ?_, ?_, low⟩
      · intro B hb C hc ne
        rcases mem_insert.mp hb with rfl | bj
        · exact each C (mem_of_mem_insert_of_ne hc ne.symm)
        rcases mem_insert.mp hc with rfl | cj
        · exact (each B bj).symm
        exact pair bj cj ne
      · rw [biUnion_insert]
        exact disjoint_union_left.mpr ⟨ar, apart⟩
      · rw [biUnion_insert, union_assoc, cover]
        exact union_sdiff_of_subset ad
      · rw [forall_mem_insert]; exact ⟨dense, good⟩
    · refine ⟨∅, D, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
      · simp
      · exact fun e ed => lt_of_not_ge fun big => large ⟨e,ed,big⟩

namespace Erasure

variable {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {H : Finset V}
  {orig : Finset V → Finset V}

/-- Adjacency of two distinct surviving edges. -/
abbrev adjacent (e f : Finset V) : Prop := f ≠ e ∧ ¬ Disjoint f e

instance decidableAdjacent : DecidableRel (adjacent (V := V)) :=
  fun e f => inferInstanceAs (Decidable (f ≠ e ∧ ¬ Disjoint f e))

/-- The reduced graph inherits the two local conditions from the original
crown prohibition and the one-erased-point property. -/
theorem clusters (sys : Erasure F orig H) (hr : 0 < r) (he : 0 < ε) (small : ε ≤ 1)
    (scale : r+1 ≤ ε*(ε^2/2*r^2))
    (width : ∀ e ∈ F, (e.card : ℝ) ≤ r)
    (cap : ∀ e ∈ F, ∀ x ∈ e, (degree F x : ℝ) ≤ 2*r) :
    ∃ J R, ClusterPartition adjacent F F J R r ε := by
  apply cluster_partition (O := fun f g => ¬ Disjoint (orig f) (orig g)) hr he small scale
  · intro e ed
    have sub : F.filter (adjacent e) ⊆ touches F e := by
      intro f hf
      obtain ⟨fd, _, hit⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨fd,hit⟩
    exact (Nat.cast_le.mpr (card_le_card sub)).trans
      (touches_bound hr.le (width e ed) (cap e ed))
  · intro e ed f hf g hg h hh fg fh gh
    obtain ⟨fd,fe,fa⟩ := mem_filter.mp hf
    obtain ⟨gd,ge,ga⟩ := mem_filter.mp hg
    obtain ⟨hd,hne,ha⟩ := mem_filter.mp hh
    exact sys.free _ (mem_image_of_mem orig ed) _ (mem_image_of_mem orig fd)
      _ (mem_image_of_mem orig gd) _ (mem_image_of_mem orig hd)
      (sys.distinct fd ed fe) (sys.distinct gd ed ge) (sys.distinct hd ed hne)
      (sys.lift_meeting fd ed fa) (sys.lift_meeting gd ed ga) (sys.lift_meeting hd ed ha)
      (not_not.mp fg) (not_not.mp fh) gh
  · intro e ed f hf
    have fd := (mem_filter.mp hf).1
    have sub : (F.filter (adjacent e)).filter
        (fun g => ¬ Disjoint (orig f) (orig g) ∧ ¬ adjacent f g) ⊆
        insert f (lost F orig e f) := by
      intro g hg
      obtain ⟨hg', hit, miss⟩ := mem_filter.mp hg
      obtain ⟨gd, _, ga⟩ := mem_filter.mp hg'
      by_cases eq : g = f
      · exact mem_insert.mpr (.inl eq)
      apply mem_insert_of_mem
      have disj : Disjoint g f := by_contra fun h => miss ⟨eq,h⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨gd,disj,ga⟩,fun h => hit h.symm⟩
    have b := (card_le_card sub).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right (sys.lost_bound (e := e) (Subset.refl F) fd) 1))
    have cap' : (e.card : ℝ)+1 ≤ r+1 := by linarith only [width e ed]
    exact le_trans (by exact_mod_cast b) cap'

end Erasure
end Petals
