import uniform.Moment
import uniform.Upper
import uniform.Loss
namespace Uniform
open Finset Petals
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V}
    {q : ℕ} {e i f g : Finset V}
set_option maxHeartbeats 1500000

theorem L_upper (unif : ∀ i ∈ E, i.card = q+1) (x : V) :
    (L (pts E x) (away E x) : ℚ) ≤ ((q : ℚ)+1)*T (pts E x) (away E x) := by
  suffices L (pts E x) (away E x) ≤ (q+1)*T (pts E x) (away E x) by exact_mod_cast this
  unfold L T
  rw [mul_sum]
  apply sum_le_sum
  intro f hf
  rw [sq]
  exact Nat.mul_le_mul_right _ (k_le unif hf)

theorem B_upper (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E) (x : V) :
    (degree E x : ℚ)*q*B (pts E x) (away E x) + (L (pts E x) (away E x) : ℚ)^2 ≤
    (degree E x : ℚ)*q*((T (pts E x) (away E x) : ℚ)^2 + (q : ℚ)*L (pts E x) (away E x)) := by
  have sm : ∀ f ∈ away E x, f.card ≤ q+1 := fun f hf => (unif f (mem_filter.mp hf).1).le
  have ln : Linear (away E x) := fun f hf g hg => lin f (mem_filter.mp hf).1 g (mem_filter.mp hg).1
  have b := weightedPairs (pts E x) (away E x) sm ln
  rw [pts_card unif lin] at b
  exact_mod_cast b

theorem sufficient (unif : ∀ i ∈ E, i.card = q+1) (lin : Linear E) {μ : ℚ}
    (avg : ∑ y ∈ pts E x, h q (degree E y) = ((pts E x).card : ℚ)*μ)
    (hq : 4 ≤ q) {w : ℚ} (wp : 0 ≤ w)
    (upper : (A E x : ℚ) ≤ w * T (pts E x) (away E x)) :
    ∑ y ∈ pts E x, charge q (degree E y) ≤ ((pts E x).card : ℚ)*q*w := by
  let N := ((pts E x).card : ℚ)
  let t := (T (pts E x) (away E x) : ℚ)
  let s := ∑ y ∈ pts E x, loss q (degree E y)
  have nn : 0 ≤ N := Nat.cast_nonneg _
  have sn : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have qp : (4 : ℚ) ≤ q := by exact_mod_cast hq
  have eq : t = N*((q : ℚ)+μ) := T_eq lin avg
  have total : ∑ y ∈ pts E x, charge q (degree E y) =
      (q : ℚ)*(q-1:ℚ)*(N*μ)-s := by
    unfold charge
    rw [sum_sub_distrib,← mul_sum,avg]
  rw [total]
  by_cases sm : ((q : ℚ)-1)*μ ≤ w
  · have le := mul_le_mul_of_nonneg_left sm (mul_nonneg nn (Nat.cast_nonneg q))
    change _ ≤ N * q * w
    linarith only [le,sn]
  have mp : 0 ≤ μ := by
    by_contra! h
    exact sm ((mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (q : ℚ)-1) h.le).trans wp)
  have b1 : t * (((q : ℚ)-1)*μ - w) ≤ s := by
    have low := A_lower unif lin avg
    have center := centered_moment avg
    rw [eq]
    change _ ≤ w*t at upper
    rw [eq] at upper
    unfold N s at *
    linarith only [low,center,upper]
  have b2 : N*(q : ℚ) ≤ t := by rw [eq]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right mp) nn
  have b3 := (mul_le_mul_of_nonneg_right b2 (sub_nonneg.mpr (le_of_not_ge sm))).trans b1
  change _ ≤ N * q * w
  linarith only [b3]

theorem small_charge {d a : ℕ} (hq : 4 ≤ q) (small : d < q+3) (upper : a ≤ 2*q+1) :
    charge q a ≤ cost q d := by
  have qa : (4 : ℚ) ≤ q := by exact_mod_cast hq
  have da : (d : ℚ) ≤ q+2 := by exact_mod_cast (show d ≤ q+2 by omega)
  have aa : (a : ℚ) ≤ 2*q+1 := by exact_mod_cast upper
  have pp : p q d ≤ 1 / ((q : ℚ)+1) := by
    unfold p h
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have pl : p q d ≤ 1 / (q : ℚ) :=
    pp.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have p1 : p q d * q ≤ 1 := (le_div_iff₀ (by linarith : 0 < (q:ℚ))).mp pl
  have low := mul_le_mul_of_nonneg_left (show h q a ≤ q by unfold h; linarith)
    (show 0 ≤ (q : ℚ)*(q-1:ℚ) from mul_nonneg (by positivity) (by linarith))
  have e : eps q d = 0 := by simp [eps,small]
  have ln : 0 ≤ loss q a := sq_nonneg _
  unfold charge cost
  rw [e]
  linarith only [low,ln,mul_le_mul_of_nonneg_left p1 (sq_nonneg (q : ℚ))]

theorem local_estimate (hq : 4 ≤ q) (unif : ∀ i ∈ E, i.card = q+1)
    (lin : Linear E) (free : CrownFree E) (big : q+3 ≤ degree E x) (low : degree E x ≤ 2*q+1)
    (neighbors : ∀ y ∈ pts E x, degree E y ≤ 2*q+1) :
    ∑ y ∈ pts E x, charge q (degree E y) ≤ ((pts E x).card : ℚ)*cost q (degree E x) := by
  let μ := (∑ y ∈ pts E x, h q (degree E y)) / (pts E x).card
  have pos : 0 < (pts E x).card := by
    rw [pts_card unif lin]
    exact Nat.mul_pos (by omega) (by omega)
  have avg : ∑ y ∈ pts E x, h q (degree E y) = ((pts E x).card : ℚ)*μ :=
    (mul_div_cancel₀ _ (show ((pts E x).card : ℚ) ≠ 0 by exact_mod_cast pos.ne')).symm
  have upper := A_upper unif lin free big low
  have Lb := L_upper unif x
  let w := (q : ℚ)^2*(1-p q (degree E x)-eps q (degree E x))
  have wp : 0 ≤ w := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (eps_le hq big low))
  have improve : (A E x : ℚ) ≤ w * T (pts E x) (away E x) := by
    rcases (Nat.cast_nonneg (α := ℚ) (T (pts E x) (away E x))).eq_or_lt with z | tp
    · have lz := Nat.cast_nonneg (α := ℚ) (L (pts E x) (away E x))
      rw [← z,mul_zero] at Lb
      rw [← z, Lb.antisymm lz] at upper
      simp only [mul_zero,sub_zero] at upper
      rw [← z,mul_zero]
      exact nonpos_of_mul_nonpos_right upper (by positivity)
    have te := T_eq lin avg
    rw [pts_card unif lin,Nat.cast_mul] at te
    exact improvement hq big low tp (Nat.cast_nonneg _) Lb (low_moment unif lin avg neighbors)
      te upper (A_pair unif lin free big low) (B_upper unif lin x)
  refine (sufficient unif lin avg hq wp improve).trans_eq ?_
  unfold cost w
  ring
end Uniform
