import crown.Clusters

namespace Petals
open Finset Erasure

variable {V : Type*} [DecidableEq V] {U : Finset V}
  {E A R : Finset (Finset V)} {C : Finset (Finset (Finset V))} {r ε : ℝ}

private theorem lower_incidence (inside : ∀ e ∈ E, e ⊆ U) (w : V → ℝ) :
    ∑ x ∈ U, (degree E x : ℝ) * w x = ∑ e ∈ E, ∑ x ∈ e, w x := by
  calc
    _ = ∑ x ∈ U, ∑ e ∈ E, if x ∈ e then w x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      rw [sum_ite_mem, inter_eq_right.mpr (inside e he)]

/-- Off the diagonal each meeting contributes exactly one point. -/
private theorem lower_row (lin : Linear E) {e : Finset V} (he : e ∈ E) :
    ∑ x ∈ e, (degree E x : ℝ) = ((E.filter (adjacent e)).card : ℝ) + e.card := by
  calc
    _ = ∑ g ∈ E, ((e ∩ g).card : ℝ) := by
      simp only [degree, ← sum_boole]
      rw [sum_comm]
      simp only [sum_boole, filter_mem_eq_inter]
    _ = ∑ g ∈ E, ((if adjacent e g then (1:ℝ) else 0) +
        (if g = e then (e.card:ℝ) else 0)) := by
      apply sum_congr rfl
      intro g hg
      by_cases eq : g = e
      · subst g
        simp [adjacent]
      rw [ite_eq_right eq, add_zero]
      by_cases dis : Disjoint g e
      · simp [adjacent, dis, disjoint_iff_inter_eq_empty.mp dis.symm]
      rw [ite_eq_left (show adjacent e g from ⟨eq,dis⟩)]
      obtain ⟨x, xg, xe⟩ := not_disjoint_iff.mp dis
      have lower : 1 ≤ (e ∩ g).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨xe,xg⟩⟩
      exact_mod_cast le_antisymm (lin e he g hg (Ne.symm eq)) lower
    _ = _ := by simp [sum_add_distrib, sum_boole, he]

private theorem lower_energy (lin : Linear E) (inside : ∀ e ∈ E, e ⊆ U) :
    ∑ x ∈ U, (degree E x : ℝ)^2 =
      ∑ e ∈ E, (((E.filter (adjacent e)).card : ℝ) + e.card) := by
  simp only [sq]
  rw [lower_incidence inside]
  exact sum_congr rfl fun _ he => lower_row lin he

private theorem cluster_lower (lin : Linear A) (inside : ∀ e ∈ A, e ⊆ U)
    (dense : DenseCluster adjacent E A r ε) :
    (1-2*ε)*A.card ≤ ∑ x ∈ U, (degree A x : ℝ)^2 / A.card := by
  rcases A.eq_empty_or_nonempty with emp | nonempty
  · simp [emp]
  have pos : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr nonempty
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  rw [le_div_iff₀ pos, lower_energy lin inside, mul_comm ((1-2*ε)*A.card),
    ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro e he
  exact (dense.2.2.2 e he).trans (le_add_of_nonneg_right (by positivity))

private theorem cluster_card_sum (part : ClusterPartition adjacent E E C R r ε) :
    ∑ A ∈ C, (A.card : ℝ) = (E.card : ℝ) - R.card := by
  have count := congrArg Finset.card part.2.2.1
  rw [card_union_of_disjoint part.2.1, card_biUnion part.1] at count
  rw [eq_sub_iff_add_eq]
  exact_mod_cast count

/-- Each cluster contributes its size times the minimum internal density. -/
theorem ClusterPartition.energy_lower (part : ClusterPartition adjacent E E C R r ε)
    (lin : Linear E) (inside : ∀ e ∈ E, e ⊆ U) :
    (1-2*ε)*((E.card : ℝ)-R.card) ≤
      ∑ x ∈ U, ∑ A ∈ C, (degree A x : ℝ)^2 / A.card := by
  rw [← cluster_card_sum part, mul_sum, sum_comm]
  apply sum_le_sum
  intro A ha
  have dense := part.2.2.2.1 A ha
  obtain ⟨e, _, sub⟩ := dense.1
  have ae : A ⊆ E := sub.trans (filter_subset _ _)
  exact cluster_lower (fun f hf g hg => lin f (ae hf) g (ae hg))
    (fun f hf => inside f (ae hf)) dense

/-- Disjointness and the size threshold bound the number of clusters. -/
theorem ClusterPartition.count_le (part : ClusterPartition adjacent E E C R r ε) :
    (C.card : ℝ)*(ε^2/2*r^2) ≤ E.card := by
  calc
    _ = ∑ _A ∈ C, ε^2/2*r^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ A ∈ C, (A.card : ℝ) := sum_le_sum fun A ha => (part.2.2.2.1 A ha).2.1
    _ ≤ _ := by rw [cluster_card_sum part]; exact sub_le_self _ (by positivity)

/-- Cauchy on the residual degrees cancels one factor of the edge count.
The empty residual needs no cancellation. -/
theorem ClusterPartition.residual_le (part : ClusterPartition adjacent E E C R r ε)
    (hr : 1 ≤ r) (he : 0 ≤ ε) (lin : Linear E) (inside : ∀ e ∈ E, e ⊆ U)
    (lower : ∀ e ∈ E, r-1 ≤ (e.card : ℝ)) (upper : ∀ e ∈ E, (e.card : ℝ) ≤ r) :
    (R.card:ℝ)*(r-1)^2 ≤ (ε*r^2+r)*U.card := by
  have hr' : 0 ≤ r := by linarith
  rcases R.eq_empty_or_nonempty with emp | nonempty
  · rw [emp, card_empty, Nat.cast_zero, zero_mul]
    positivity
  have pos : (0:ℝ) < R.card := by exact_mod_cast card_pos.mpr nonempty
  have re : R ⊆ E := by rw [← part.2.2.1]; exact subset_union_right
  have incl (e : Finset V) (here : e ∈ R) := inside e (re here)
  have linR : Linear R := fun e he f hf => lin e (re he) f (re hf)
  have first : (R.card:ℝ)*(r-1) ≤ ∑ x ∈ U, (degree R x : ℝ) := by
    have eq := lower_incidence incl (fun _ => 1)
    simp only [mul_one, sum_const, nsmul_eq_mul] at eq
    rw [eq, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => lower e (re he)
  have second : ∑ x ∈ U, (degree R x : ℝ)^2 ≤ (R.card:ℝ)*(ε*r^2+r) := by
    rw [lower_energy linR incl, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun e here =>
      add_le_add (part.2.2.2.2 e here).le (upper e (re here))
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    _ = ((R.card:ℝ)*(r-1))^2 := by ring
    _ ≤ (∑ x ∈ U, (degree R x : ℝ))^2 :=
      pow_le_pow_left₀ (mul_nonneg pos.le (sub_nonneg.mpr hr)) first 2
    _ ≤ (U.card : ℝ) * (∑ x ∈ U, (degree R x : ℝ)^2) := by
      simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (fun x => (degree R x : ℝ))
    _ ≤ (U.card : ℝ) * ((R.card:ℝ)*(ε*r^2+r)) :=
      mul_le_mul_of_nonneg_left second (by positivity)
    _ = _ := by ring

end Petals
