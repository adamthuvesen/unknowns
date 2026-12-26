import crown.Weak
import crown.Rare

namespace Petals
open Finset
variable {V : Type*} [DecidableEq V]
  {C : Finset (Finset (Finset V))} {A E : Finset (Finset V)}
  {r τ δ η : ℝ} {K : ℕ}

theorem deg_mono {D : Finset (Finset V)} (sub : D ⊆ E) (x : V) :
    degree D x ≤ degree E x := card_le_card (filter_subset_filter _ sub)

theorem touch_swap (A E : Finset (Finset V)) :
    ∑ f ∈ E, ((touches A f).card : ℝ) = ∑ e ∈ A, ((touches E e).card : ℝ) := by
  simp only [touches, ← sum_boole]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by simp only [disjoint_comm]

theorem strong_mass (hr : 0 < r) (hd : 0 < δ)
    (disj : (C : Set (Finset (Finset V))).PairwiseDisjoint id)
    (sub : C.biUnion id ⊆ E) (inC : A ∈ C)
    (cap : ∀ x, (degree E x : ℝ) ≤ 2*r) (size : (A.card : ℝ) ≤ 2*r^2)
    (width : ∀ f ∈ E, (f.card : ℝ) ≤ r)
    {W : Finset (Finset V)}
    (keep : ∀ g ∈ E, g ∉ A → g ∉ W → δ*r^2 ≤ ((touches A g).card : ℝ)) :
    ∑ B ∈ C.erase A, ((B \ W).card : ℝ) ≤ 4*r^2/δ := by
  have incl (B : Finset (Finset V)) (hb : B ∈ C) : B ⊆ E :=
    fun f hf => sub (mem_biUnion.mpr ⟨B,hb,hf⟩)
  apply (mul_le_mul_iff_left₀ (show 0 < δ*r^2 by positivity)).mp
  calc
    _ ≤ ∑ B ∈ C.erase A, ∑ g ∈ B, ((touches A g).card : ℝ) := by
      rw [sum_mul]
      apply sum_le_sum
      intro B hb
      obtain ⟨ne,hb⟩ := mem_erase.mp hb
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum (s := B \ W) (g := fun g => ((touches A g).card : ℝ)) ?_).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity))
      intro g hg
      obtain ⟨bg,wg⟩ := mem_sdiff.mp hg
      exact keep g (incl B hb bg) (disjoint_left.mp (disj hb inC ne) bg) wg
    _ ≤ ∑ g ∈ E, ((touches A g).card : ℝ) := by
      have disj' : (↑(C.erase A) : Set (Finset (Finset V))).PairwiseDisjoint id :=
        fun _ h _ k => disj (mem_of_mem_erase h) (mem_of_mem_erase k)
      change (∑ B ∈ C.erase A, ∑ g ∈ id B, ((touches A g).card : ℝ)) ≤ _; rw [← sum_biUnion disj']
      exact sum_le_sum_of_subset_of_nonneg
        ((biUnion_subset_biUnion_of_subset_left id (erase_subset _ _)).trans sub)
        (fun _ _ _ => by positivity)
    _ ≤ (A.card : ℝ) * (2*r^2) := by
      rw [touch_swap, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun e he =>
        touches_bound hr.le (width e (incl A inC he)) (fun x _ => cap x)
    _ ≤ 2*r^2 * (2*r^2) := mul_le_mul_of_nonneg_right size (by positivity)
    _ = _ := by field_simp; ring

theorem Erasure.restrict {D : Finset (Finset V)} {O : Finset V → Finset V} {H : Finset V}
    (sys : Erasure E O H) (sub : D ⊆ E) : Erasure D O H := by
  have incl := image_subset_image (f := O) sub
  exact ⟨fun e he => sys.erase e (sub he),fun e he => sys.one e (sub he),
    fun e he f hf => sys.linear e (incl he) f (incl hf),
    fun e he f hf g hg h hh => sys.free e (incl he) f (incl hf) g (incl hg) h (incl hh)⟩

noncomputable def exceptionalCost (r τ δ η : ℝ) :=
  4*r/τ^2 + 8*r/τ^3 + 8*δ*r^2/τ^4 + 32*η*r^2/(δ*τ^2)

theorem local_lists {O : Finset V → Finset V} {H U : Finset V}
    (sys : Erasure E O H)
    (hr : 0 < r) (ht : 0 < τ) (hd : 0 < δ) (he : 0 < η) (big : 4 ≤ τ*r)
    (enough : 1+4/(δ*η) ≤ (K : ℝ))
    (disj : (C : Set (Finset (Finset V))).PairwiseDisjoint id)
    (sub : C.biUnion id ⊆ E) (inC : A ∈ C)
    (cap : ∀ x, (degree E x : ℝ) ≤ 2*r) (size : (A.card : ℝ) ≤ 2*r^2)
    (width : ∀ f ∈ E, (f.card : ℝ) ≤ r)
    (dense : ∀ e ∈ A, 2*δ*r^2 + 2*r < ((touches A e).card : ℝ)) :
    ∃ (bad : Finset V) (near : Finset (Finset (Finset V))),
    (bad.card : ℝ) ≤ exceptionalCost r τ δ η ∧ near.card ≤ K ∧
    ∀ x ∈ U, x ∉ bad → τ*r ≤ (degree A x : ℝ) →
      ∀ B ∈ C, τ*r ≤ (degree B x : ℝ) → B ∈ near := by
  classical
  let W := (E \ A).filter fun g => ((touches A g).card : ℝ) ≤ δ*r^2
  let T := U.filter fun x => τ*r ≤ (degree A x : ℝ) ∧ τ*r/2 ≤ (degree W x : ℝ)
  let G (B : Finset (Finset V)) := B \ W
  let small := (C.erase A).filter fun B => ((G B).card : ℝ) ≤ η*r^2
  let close := (C.erase A) \ small
  let F (B : Finset (Finset V)) := U.filter fun x => τ*r/2 ≤ (degree (G B) x : ℝ)
  have incl (B : Finset (Finset V)) (hb : B ∈ C) : B ⊆ E :=
    fun f hf => sub (mem_biUnion.mpr ⟨B,hb,hf⟩)
  have sW : A ∪ W ⊆ E := union_subset (incl A inC)
    ((filter_subset _ _).trans sdiff_subset)
  have dW : Disjoint A W := disjoint_left.mpr fun _ ha hw =>
    (mem_sdiff.mp (mem_filter.mp hw).1).2 ha
  have few := weak_points_of_erasure (T := T) hr ht hd.le (sys.restrict sW) dW
    (fun g hg => width g (sW hg))
    (fun x => (Nat.cast_le.mpr (deg_mono sW x)).trans (cap x))
    (fun _ hx => (mem_filter.mp hx).2.1) (fun _ hx => (mem_filter.mp hx).2.2)
    (fun _ hg => (mem_filter.mp hg).2) dense size
  have total : ∑ B ∈ C.erase A, ((G B).card : ℝ) ≤ 4*r^2/δ := by
    apply strong_mass hr hd disj sub inC cap size width
    exact fun g hg ha hw => le_of_not_ge fun h => hw (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,ha⟩,h⟩)
  have mass (J : Finset (Finset (Finset V))) (hj : J ⊆ C.erase A) :
      ∑ B ∈ J, ((G B).card : ℝ) ≤ 4*r^2/δ :=
    (sum_le_sum_of_subset_of_nonneg hj (by intros; positivity)).trans total
  have sparse := rare_union small G F hr ht hd he big
    (fun B hb => (sys.restrict (show G B ⊆ E from
      sdiff_subset.trans (incl B (mem_of_mem_erase (mem_filter.mp hb).1)))).reduced_linear)
    (fun _ _ _ hx => (mem_filter.mp hx).2)
    (fun _ hb => (mem_filter.mp hb).2) (mass _ (filter_subset _ _))
  refine ⟨T ∪ small.biUnion F,insert A close,?_,?_,?_⟩
  · have u : ((T ∪ small.biUnion F).card : ℝ) ≤ T.card + ((small.biUnion F).card : ℝ) :=
      by exact_mod_cast card_union_le _ _
    exact u.trans (add_le_add few sparse)
  · have bd : (close.card : ℝ) ≤ 4/(δ*η) := by
      apply (mul_le_mul_iff_left₀ (show 0 < η*r^2 by positivity)).mp
      calc
        _ = ∑ _B ∈ close, η*r^2 := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ B ∈ close, ((G B).card : ℝ) := by
          apply sum_le_sum
          intro B hb
          obtain ⟨hb,hbs⟩ := mem_sdiff.mp hb
          exact le_of_not_ge fun h => hbs (mem_filter.mpr ⟨hb,h⟩)
        _ ≤ _ := (mass close sdiff_subset).trans_eq (by field_simp)
    have h : (close.card : ℝ) + 1 ≤ K := by linarith
    exact (card_insert_le _ _).trans (by exact_mod_cast h)
  · intro x hx clean ax B hb bx
    by_cases eq : B = A
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,hb⟩,?_⟩
    intro bs
    have low : (degree W x : ℝ) < τ*r/2 := lt_of_not_ge fun g =>
      clean (mem_union_left _ (mem_filter.mpr ⟨hx,ax,g⟩))
    have cover : B.filter (x ∈ ·) ⊆ (G B).filter (x ∈ ·) ∪ W.filter (x ∈ ·) := by
      intro f hf
      obtain ⟨fb,xf⟩ := mem_filter.mp hf
      by_cases w : f ∈ W
      · exact mem_union_right _ (mem_filter.mpr ⟨w,xf⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨fb,w⟩,xf⟩)
    have bound : (degree B x : ℝ) ≤ (degree (G B) x : ℝ) + degree W x := by
      unfold degree
      exact_mod_cast (card_le_card cover).trans (card_union_le _ _)
    exact clean (mem_union_right _ (mem_biUnion.mpr ⟨B,bs,mem_filter.mpr ⟨hx,by linarith⟩⟩))
end Petals
