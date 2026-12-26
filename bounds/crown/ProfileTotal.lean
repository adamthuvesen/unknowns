import crown.ProfileSum

namespace Petals
open Finset
variable {K B : ℕ} {r τ c ρ : ℝ}

/-- The first grid line strictly above d is at most B. -/
private theorem profile_bin (hr : 0 < r) (cover : 2 < (B : ℝ)*ρ) {d : ℝ}
    (hd : 0 ≤ d) (cap : d ≤ 2*r) :
    ∃ b : Fin B, (b.val : ℝ)*ρ*r ≤ d ∧ d ≤ (b.val : ℝ)*ρ*r + ρ*r := by
  have top := cap.trans_lt (mul_lt_mul_of_pos_right cover hr)
  have ex : ∃ n : ℕ, d < (n : ℝ)*ρ*r := ⟨B,top⟩
  have hn := Nat.find_min' ex top
  have upper := Nat.find_spec ex
  have pos : 0 < Nat.find ex := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul, zero_mul] at upper
    exact hd.not_gt upper
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [hk] at hn upper
  refine ⟨⟨k,hn⟩,le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega)),?_⟩
  push_cast at upper
  change d ≤ (k : ℝ)*ρ*r + ρ*r
  linarith

variable {V ι : Type*} [DecidableEq V] {U Bad : Finset V}
    {C : Finset ι} {near : ι → Finset ι} {A : ι → Finset (Finset V)}

private theorem profile_incidence_cap (U : Finset V) {E : Finset (Finset V)}
    (rank : ∀ e ∈ E, (e.card : ℝ) ≤ r) :
    ∑ x ∈ U, (degree E x : ℝ) ≤ (E.card : ℝ)*r := by
  simp only [degree, ← sum_boole]
  rw [sum_comm, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro e he
  rw [sum_boole, filter_mem_eq_inter]
  exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (rank e he)

private theorem profile_degree_le {x : V} {i : ι} (hi : i ∈ C)
    (cap : (degree (C.biUnion A) x : ℝ) ≤ 2*r) : (degree (A i) x : ℝ) ≤ 2*r := by
  have sub : A i ⊆ C.biUnion A := fun _ he => mem_biUnion.mpr ⟨i,hi,he⟩
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter (x ∈ ·) sub))).trans cap

/-- Linearize each square using the degree ceiling on the selected clusters. -/
private theorem profile_small (hr : 0 < r) (hc : 0 < c)
    (disj : (C : Set ι).PairwiseDisjoint A)
    (large : ∀ i ∈ C, c*r^2 ≤ ((A i).card : ℝ)) {x : V} {T : Finset ι}
    (sub : T ⊆ C) {t : ℝ} (ht : 0 ≤ t)
    (small : ∀ i ∈ T, (degree (A i) x : ℝ) ≤ t*r) :
    ∑ i ∈ T, (degree (A i) x : ℝ)^2 / (A i).card ≤
      t/(c*r) * degree (C.biUnion A) x := by
  have deg : (degree (C.biUnion A) x : ℝ) = ∑ i ∈ C, (degree (A i) x : ℝ) := by
    simp only [degree, ← sum_boole, sum_biUnion disj]
  rw [deg, mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  calc
    _ ≤ (degree (A i) x : ℝ)^2 / (c*r^2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (large i (sub hi))
    _ ≤ (t*r * degree (A i) x) / (c*r^2) := by
      rw [sq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (small i hi) (by positivity)) (by positivity)
    _ = _ := by field_simp

variable [DecidableEq ι]

private theorem profile_rounded (hr : 0 < r) (ht : 0 < τ) (hc : 0 < c)
    (cover : 2 < (B : ℝ)*ρ)
    (disj : (C : Set ι).PairwiseDisjoint A)
    (lin : Linear (C.biUnion A))
    (cap : ∀ x ∈ U, (degree (C.biUnion A) x : ℝ) ≤ 2*r)
    (large : ∀ i ∈ C, c*r^2 ≤ ((A i).card : ℝ))
    {J : V → Finset ι}
    (sub : ∀ x ∈ U, J x ⊆ C)
    (big : ∀ x ∈ U, ∀ i ∈ J x, τ*r ≤ (degree (A i) x : ℝ))
    (locality : ∀ x ∈ U, ∀ i ∈ J x, J x ⊆ near i)
    (size : ∀ i ∈ C, (near i).card ≤ K) :
    ∑ x ∈ U, ∑ i ∈ J x, (degree (A i) x : ℝ)^2 / (A i).card ≤
      U.card + 2*r*(C.card * 2^(K*B)) + 2*ρ^2*U.card/(τ*c) := by
  let W := U.filter fun x => (J x).Nonempty
  have wu : W ⊆ U := filter_subset _ _
  have bin_ex (x : V) (i : ι) := profile_bin hr cover
    (le_min (Nat.cast_nonneg (degree (A i) x)) (by positivity)) (min_le_right _ _)
  choose bins hbins using bin_ex
  have binning : ∀ i ∈ C, ∀ b : Fin B, ∃ L : ℝ, ∀ x ∈ W, i ∈ J x → bins x i = b →
      L ≤ (degree (A i) x : ℝ) ∧ (degree (A i) x : ℝ) ≤ L + ρ*r := by
    intro i hi b
    refine ⟨(b.val : ℝ)*ρ*r, ?_⟩
    rintro x hx _ rfl
    have h := hbins x i
    rw [min_eq_left (profile_degree_le hi (cap x (wu hx)))] at h
    exact h
  have bound := degree_profile_sum hr ht hc bins
    (fun x hx => (mem_filter.mp hx).2) (fun x hx => sub x (wu hx))
    (fun x hx => locality x (wu hx)) size disj lin (fun x hx => cap x (wu hx))
    large (fun x hx => big x (wu hx)) binning
  have hcard : (W.card : ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card wu)
  calc
    _ = ∑ x ∈ W, ∑ i ∈ J x, (degree (A i) x : ℝ)^2 / (A i).card := by
      symm
      apply sum_subset wu
      intro x hx h
      have empty := not_nonempty_iff_eq_empty.mp (fun h' => h (mem_filter.mpr ⟨hx,h'⟩))
      rw [empty, sum_empty]
    _ ≤ _ := bound.trans (add_le_add (add_le_add_left hcard _)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)))

/-- Total normalized degree energy on any ground set. Outside the exceptional
set, the active clusters of a point fit in each active cluster's local list. -/
theorem degree_profile_total (hr : 0 < r) (ht : 0 < τ) (hc : 0 < c)
    (cover : 2 < (B : ℝ)*ρ)
    (disj : (C : Set ι).PairwiseDisjoint A)
    (lin : Linear (C.biUnion A))
    (cap : ∀ x ∈ U, (degree (C.biUnion A) x : ℝ) ≤ 2*r)
    (rank : ∀ e ∈ C.biUnion A, (e.card : ℝ) ≤ r)
    (large : ∀ i ∈ C, c*r^2 ≤ ((A i).card : ℝ))
    (locality : ∀ x ∈ U, x ∉ Bad → ∀ i ∈ C, ∀ j ∈ C,
      τ*r ≤ (degree (A i) x : ℝ) → τ*r ≤ (degree (A j) x : ℝ) → j ∈ near i)
    (size : ∀ i ∈ C, (near i).card ≤ K) :
    ∑ x ∈ U, ∑ i ∈ C, (degree (A i) x : ℝ)^2 / (A i).card ≤
      U.card + 2*r*(C.card * 2^(K*B)) + 2*ρ^2*U.card/(τ*c) +
      4/c * Bad.card + τ/c * (C.biUnion A).card := by
  let J (x : V) := C.filter fun i => x ∉ Bad ∧ τ*r ≤ (degree (A i) x : ℝ)
  have sub (x : V) : J x ⊆ C := filter_subset _ _
  have act {x : V} {i : ι} (hi : i ∈ J x) :
      x ∉ Bad ∧ τ*r ≤ (degree (A i) x : ℝ) := (mem_filter.mp hi).2
  have loc : ∀ x ∈ U, ∀ i ∈ J x, J x ⊆ near i :=
    fun x hx i hi j hj => locality x hx (act hi).1 i (sub x hi) j (sub x hj)
      (act hi).2 (act hj).2
  have major := profile_rounded hr ht hc cover disj lin cap large
    (fun x _ => sub x) (fun _ _ _ hi => (act hi).2) loc size
  have minor : ∑ x ∈ U, τ/(c*r) * degree (C.biUnion A) x ≤
      τ/c * (C.biUnion A).card := by
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (profile_incidence_cap U rank)
      (show 0 ≤ τ/(c*r) by positivity)).trans_eq (by field_simp)
  have exceptional : ∑ x ∈ U, (if x ∈ Bad then (4:ℝ)/c else 0) ≤ 4/c * Bad.card := by
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inter_subset_right))
      (by positivity)
  calc
    _ ≤ ∑ x ∈ U, ((∑ i ∈ J x, (degree (A i) x : ℝ)^2 / (A i).card) +
        (if x ∈ Bad then 4/c else 0) + τ/(c*r) * degree (C.biUnion A) x) := by
      apply sum_le_sum
      intro x hx
      by_cases bad : x ∈ Bad
      · have empty : J x = ∅ := eq_empty_of_forall_notMem fun _ hi => (act hi).1 bad
        rw [empty, sum_empty, zero_add, ite_eq_left bad]
        have bound := profile_small hr hc disj large (Subset.refl C) (by norm_num : (0:ℝ) ≤ 2)
          (fun _ hi => profile_degree_le hi (cap x hx))
        apply bound.trans
        apply le_add_of_le_of_nonneg _ (by positivity)
        exact (mul_le_mul_of_nonneg_left (cap x hx)
          (show 0 ≤ 2/(c*r) by positivity)).trans_eq (by field_simp; ring)
      · rw [ite_eq_right bad, add_zero, ← sum_sdiff (sub x), add_comm]
        apply add_le_add_right
        apply profile_small hr hc disj large sdiff_subset ht.le
        intro i hi
        obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
        exact le_of_not_gt fun h => hj (mem_filter.mpr ⟨hi,bad,h.le⟩)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib]
      exact add_le_add (add_le_add major exceptional) minor

end Petals
