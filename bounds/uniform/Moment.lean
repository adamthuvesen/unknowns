import uniform.Lower
namespace Uniform
open Finset Petals
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V}
    {q : ℕ} {e i f g : Finset V}
set_option maxHeartbeats 1500000

theorem T_eq (lin : Linear E) {μ : ℚ}
    (avg : ∑ y ∈ pts E x, h q (degree E y) = ((pts E x).card : ℚ)*μ) :
    (T (pts E x) (away E x) : ℚ) = (pts E x).card * ((q : ℚ)+μ) := by
  rw [← sum_deg, Nat.cast_sum]
  calc
    _ = ∑ y ∈ pts E x, ((q : ℚ)+h q (degree E y)) := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨i,hi,yi⟩ := mem_biUnion.mp hy
      exact deg_sub lin hi yi q
    _ = _ := by rw [sum_add_distrib,avg,sum_const,nsmul_eq_mul,mul_add]

theorem A_lower (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E) {μ : ℚ}
    (avg : ∑ y ∈ pts E x, h q (degree E y) = ((pts E x).card : ℚ)*μ) :
    ((pts E x).card : ℚ)*q*μ^2 + ((q : ℚ)^2 - q) * (pts E x).card * μ -
      (∑ y ∈ pts E x, h q (degree E y)^2) ≤ A E x := by
  have sm : ∑ i ∈ arms E x, H q E x i = ((pts E x).card : ℚ)*μ := by
    rw [← avg,pts,sum_biUnion (groups_disj lin x)]
    rfl
  have le : ((pts E x).card : ℚ)*q*μ^2 ≤ ∑ i ∈ arms E x, H q E x i ^ 2 := by
    have b : ∑ i ∈ arms E x, (2*(q : ℚ)*μ * H q E x i - ((q : ℚ)*μ)^2) ≤
        ∑ i ∈ arms E x, H q E x i ^ 2 := by
      apply sum_le_sum
      intro i _
      linarith only [sq_nonneg (H q E x i - (q : ℚ)*μ)]
    rw [sum_sub_distrib,← mul_sum,sm,sum_const,nsmul_eq_mul,pts_card unif lin,Nat.cast_mul] at b
    rw [pts_card unif lin,Nat.cast_mul]
    change 2*(q : ℚ)*μ*((degree E x : ℚ)*q*μ) -
      (degree E x : ℚ)*((q : ℚ)*μ)^2 ≤ _ at b
    linarith only [b]
  have low := sum_le_sum (s := arms E x) (fun i hi => lower_group unif lin hi)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sm] at low
  have ident : (∑ i ∈ arms E x, ∑ y ∈ i.erase x, h q (degree E y)^2) =
      ∑ y ∈ pts E x, h q (degree E y)^2 := by rw [pts,sum_biUnion (groups_disj lin x)]
  rw [ident] at low
  rw [A_eq lin]
  simp only [Nat.cast_sum]
  linarith only [le,low]

theorem low_moment (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E) {μ : ℚ}
    (avg : ∑ y ∈ pts E x, h q (degree E y) = ((pts E x).card : ℚ)*μ)
    (low : ∀ y ∈ pts E x, degree E y ≤ 2*q+1) :
    (T (pts E x) (away E x) : ℚ) * q * (μ-1) ≤ A E x := by
  have le : ∑ y ∈ pts E x, h q (degree E y)^2 ≤
      ∑ _ ∈ pts E x, (q : ℚ)^2 := by
    apply sum_le_sum
    intro y hy
    obtain ⟨i,hi,yi⟩ := mem_biUnion.mp hy
    have hh := degree_minus lin hi yi
    have sm : 1 ≤ (degree E y : ℚ) := by exact_mod_cast (show 1 ≤ degree E y by omega)
    have bg : (degree E y : ℚ) ≤ 2*q+1 := by exact_mod_cast low y hy
    unfold h
    linarith only [mul_nonneg (sub_nonneg.mpr bg) (sub_nonneg.mpr sm)]
  rw [sum_const,nsmul_eq_mul] at le
  rw [T_eq lin avg]
  linarith only [A_lower unif lin avg,le]

theorem centered_moment {μ : ℚ}
    (avg : ∑ y ∈ pts E x, h q (degree E y) = ((pts E x).card : ℚ)*μ) :
    (∑ y ∈ pts E x, h q (degree E y)^2) - (pts E x).card * μ^2 ≤
    ∑ y ∈ pts E x, loss q (degree E y) := by
  let c := ((q : ℚ)+1)/2
  have eq : ∑ y ∈ pts E x, loss q (degree E y) =
      ∑ y ∈ pts E x, (h q (degree E y)^2 - 2*c*h q (degree E y) + c^2) := by
    apply sum_congr rfl
    intro y _
    unfold loss c
    ring
  rw [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,avg,sum_const,nsmul_eq_mul]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) (pts E x).card) (sq_nonneg (μ-c))]

end Uniform
