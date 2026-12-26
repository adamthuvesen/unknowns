import crown.Petals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Petals
open Finset
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {U : Finset V}

private theorem profile_incidence (U : Finset V) (E : Finset (Finset V)) :
    ∑ x ∈ U, (degree E x : ℝ) = ∑ e ∈ E, ((U ∩ e).card : ℝ) := by
  simp only [degree, ← sum_boole]
  rw [sum_comm]
  simp only [sum_boole, filter_mem_eq_inter]

/-- Count ordered pairs in each edge. Off the diagonal each pair occurs at most once. -/
theorem profile_pairs (lin : Linear E) {D : ℝ}
    (cap : ∀ x ∈ U, (degree E x : ℝ) ≤ D) :
    ∑ e ∈ E, ((U ∩ e).card : ℝ)^2 ≤ (U.card : ℝ)^2 + D * U.card := by
  calc
    _ = ∑ x ∈ U, ∑ e ∈ E.filter (x ∈ ·), ((U ∩ e).card : ℝ) := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_ite_mem, sum_const, nsmul_eq_mul, sq]
    _ ≤ ∑ _x ∈ U, ((U.card : ℝ) + D) := by
      apply sum_le_sum
      intro x hx
      rw [← profile_incidence]
      calc
        _ ≤ ∑ y ∈ U, (1 + if x = y then D else 0) := by
          apply sum_le_sum
          intro y _
          by_cases h : x = y
          · subst y
            rw [ite_eq_left rfl]
            have hsub : degree (E.filter (x ∈ ·)) x ≤ degree E x :=
              card_le_card (filter_subset _ _)
            have : (degree (E.filter (x ∈ ·)) x : ℝ) ≤ D :=
              (Nat.cast_le.mpr hsub).trans (cap x hx)
            linarith
          rw [ite_eq_right h, add_zero]
          suffices degree (E.filter (x ∈ ·)) y ≤ 1 by exact_mod_cast this
          apply card_le_one_iff.mpr
          intro e f he hf
          obtain ⟨he,hye⟩ := mem_filter.mp he
          obtain ⟨hf,hyf⟩ := mem_filter.mp hf
          obtain ⟨he,hxe⟩ := mem_filter.mp he
          obtain ⟨hf,hxf⟩ := mem_filter.mp hf
          exact by_contra fun ne => lin.excludes he hf (Ne.symm ne) hxe hye hxf h hyf
        _ = _ := by simp [sum_add_distrib, hx]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

omit [DecidableEq V] in
/-- Compare the variance with the squared distances to a common bin endpoint. -/
private theorem profile_variance (f : V → ℝ) {L w : ℝ}
    (bin : ∀ x ∈ U, L ≤ f x ∧ f x ≤ L + w) :
    (U.card : ℝ) * (∑ x ∈ U, f x ^ 2) ≤
      (∑ x ∈ U, f x)^2 + (U.card : ℝ)^2 * w^2 := by
  have bound : ∑ x ∈ U, (f x ^ 2 - 2*L*f x + L^2) ≤ (U.card : ℝ)*w^2 := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    obtain ⟨hl,hu⟩ := bin x hx
    rw [show f x ^ 2 - 2*L*f x + L^2 = (f x - L)^2 by ring]
    exact (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at bound
  have h := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) U.card)
  linarith only [h, sq_nonneg ((∑ x ∈ U, f x) - U.card * L)]

private theorem profile_cauchy (E : Finset (Finset V)) (U : Finset V) :
    (∑ x ∈ U, (degree E x : ℝ))^2 ≤
      (E.card : ℝ) * ∑ e ∈ E, ((U ∩ e).card : ℝ)^2 := by
  rw [profile_incidence]
  simpa using sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ))
    (fun e => ((U ∩ e).card : ℝ))

private theorem profile_cluster {r c ρ L : ℝ} (hr : 0 < r) (hc : 0 < c)
    (large : c*r^2 ≤ (E.card : ℝ))
    (bin : ∀ x ∈ U, L ≤ (degree E x : ℝ) ∧ (degree E x : ℝ) ≤ L + ρ*r) :
    (U.card : ℝ) * (∑ x ∈ U, (degree E x : ℝ)^2 / E.card) ≤
      (∑ e ∈ E, ((U ∩ e).card : ℝ)^2) + (U.card : ℝ)^2 * ρ^2 / c := by
  have ha : (0 : ℝ) < E.card := lt_of_lt_of_le (by positivity) large
  have h := (profile_variance (fun x => (degree E x : ℝ)) bin).trans
    (add_le_add_left (profile_cauchy E U) _)
  calc
    _ = ((U.card : ℝ) * ∑ x ∈ U, (degree E x : ℝ)^2) / E.card := by
      simp only [div_eq_mul_inv, ← sum_mul, mul_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right h ha.le
    _ = (∑ e ∈ E, ((U ∩ e).card : ℝ)^2) + (U.card : ℝ)^2 * (ρ*r)^2 / E.card := by
      rw [add_div, mul_div_cancel_left₀ _ ha.ne']
    _ ≤ _ := by
      apply add_le_add_right
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) large).trans_eq
        (by field_simp)

variable {ι : Type*} {J : Finset ι} {A : ι → Finset (Finset V)} {r τ c ρ : ℝ}

private theorem profile_count (hr : 0 < r) (ht : 0 < τ)
    (disj : (J : Set ι).PairwiseDisjoint A) {x : V}
    (cap : (degree (J.biUnion A) x : ℝ) ≤ 2*r)
    (big : ∀ i ∈ J, τ*r ≤ (degree (A i) x : ℝ)) :
    (J.card : ℝ) ≤ 2 / τ := by
  have h : (J.card : ℝ) * (τ*r) ≤ 2*r := by
    calc
      _ = ∑ _i ∈ J, τ*r := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ J, (degree (A i) x : ℝ) := sum_le_sum big
      _ = (degree (J.biUnion A) x : ℝ) := by
        simp only [degree, ← sum_boole, sum_biUnion disj]
      _ ≤ _ := cap
  rw [← mul_assoc] at h
  exact (le_div_iff₀ ht).mpr ((mul_le_mul_iff_left₀ hr).mp h)

/-- A profile class consists of points large in each selected cluster and
lying in one degree bin per cluster. The clusters need only be edge-disjoint.
The first two terms count pairs and the last term bounds the rounding error. -/
theorem degree_profile_class (hr : 0 < r) (ht : 0 < τ) (hc : 0 < c)
    (disj : (J : Set ι).PairwiseDisjoint A)
    (lin : Linear (J.biUnion A))
    (cap : ∀ x ∈ U, (degree (J.biUnion A) x : ℝ) ≤ 2*r)
    (large : ∀ i ∈ J, c*r^2 ≤ ((A i).card : ℝ))
    (big : ∀ x ∈ U, ∀ i ∈ J, τ*r ≤ (degree (A i) x : ℝ))
    (bins : ∀ i ∈ J, ∃ L : ℝ, ∀ x ∈ U,
      L ≤ (degree (A i) x : ℝ) ∧ (degree (A i) x : ℝ) ≤ L + ρ*r) :
    ∑ x ∈ U, ∑ i ∈ J, (degree (A i) x : ℝ)^2 / (A i).card ≤
      U.card + 2*r + 2*ρ^2*U.card/(τ*c) := by
  rcases U.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · subst U
    simp [hr.le]
  have hu : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have hj := profile_count hr ht disj (cap x hx) (big x hx)
  have pairs := profile_pairs lin cap
  rw [sum_biUnion disj] at pairs
  apply (mul_le_mul_iff_right₀ hu).mp
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ i ∈ J, ((∑ e ∈ A i, ((U ∩ e).card : ℝ)^2) + (U.card : ℝ)^2 * ρ^2 / c) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨L,bin⟩ := bins i hi
      exact profile_cluster hr hc (large i hi) bin
    _ ≤ (U.card : ℝ)^2 + 2*r*U.card + (2/τ) * ((U.card : ℝ)^2 * ρ^2 / c) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add pairs (mul_le_mul_of_nonneg_right hj (by positivity))
    _ = _ := by ring

end Petals
