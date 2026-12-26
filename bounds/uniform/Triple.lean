import uniform.Average
namespace Uniform
open Finset Petals
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V}
    {q : ℕ} {e i f g : Finset V}
set_option maxHeartbeats 1500000

def full (E : Finset (Finset V)) (x : V) :=
  (away E x).filter (fun f => k (pts E x) f = 3)

/-- At rank three and degree five, a disjoint pair sharing a group
must meet three groups each and share exactly one. -/
theorem full_pairs (unif : ∀ i ∈ E, i.card = 3) (lin : Linear E) (free : CrownFree E)
    (dx : degree E x = 5) : 9*A E x ≤ B (pts E x) (full E x) := by
  unfold A B full
  rw [mul_sum,sum_filter]
  apply sum_le_sum
  intro f hf
  rw [mul_sum]
  simp only [sum_filter]
  have expand (u : Finset V → ℕ) :
      (if k (pts E x) f = 3 then ∑ a ∈ away E x, u a else 0) =
      ∑ a ∈ away E x, if k (pts E x) f = 3 then u a else 0 := by
    rw [sum_ite_irrel,sum_const_zero]
  rw [expand]
  apply sum_le_sum
  intro g hg
  by_cases pos : 0 < Afg E x f g
  · have eq := pair_eq lin free hf hg pos
    have lf := k_le (q := 2) unif hf
    have lg := k_le (q := 2) unif hg
    have dis : Disjoint f g := by
      unfold Afg at pos
      split at pos
      · assumption
      · omega
    rw [ite_eq_left (show k (pts E x) f = 3 by omega),
        ite_eq_left (show k (pts E x) g = 3 by omega),ite_eq_left dis]
    rw [show Afg E x f g = 1 by omega, show k (pts E x) f = 3 by omega,
      show k (pts E x) g = 3 by omega]
    decide
  · rw [Nat.eq_zero_of_not_pos pos,mul_zero]
    exact Nat.zero_le _

theorem triple_upper (unif : ∀ i ∈ E, i.card = 3) (lin : Linear E) (free : CrownFree E)
    (dx : degree E x = 5) :
    90*A E x ≤ T (pts E x) (away E x)^2 + 60*T (pts E x) (away E x) := by
  let F := full E x
  let Y := pts E x
  have sub : F ⊆ away E x := filter_subset _ _
  have sf : F ⊆ E := Subset.trans sub (filter_subset _ _)
  have size : ∀ f ∈ F, f.card ≤ 2+1 := fun f hf => (unif f (sf hf)).le
  have ln : Linear F := fun a ha b hb => lin a (sf ha) b (sf hb)
  have count := weightedPairs Y F size ln
  have n : Y.card = 10 := by rw [show Y = _ from rfl,pts_card (q := 2) unif lin,dx]
  have eq : L Y F = 3*T Y F := by
    unfold L T
    rw [mul_sum]
    apply sum_congr rfl
    intro f hf
    rw [show k Y f = 3 from (mem_filter.mp hf).2]
    decide
  rw [n,eq] at count
  have le : T Y F ≤ T Y (away E x) := sum_le_sum_of_subset sub
  have major : 9*A E x ≤ B Y F := full_pairs unif lin free dx
  have top := Nat.mul_le_mul le le
  change _ ≤ T Y (away E x)^2 + 60*T Y (away E x)
  linarith only [count,major,top,le]

private def correction (d : ℕ) : ℚ :=
  (154/45 * (h 2 d - 1) - (h 2 d - 1)^2 - 17/225)/17

private theorem five : ∀ i : Fin 5, (11/15 : ℚ) - 3/((i.val : ℚ)+1) ≤ correction (i.val+1) := by
  decide +kernel

theorem triple_payment (unif : ∀ i ∈ E, i.card = 3) (lin : Linear E) (free : CrownFree E)
    (dx : degree E x = 5) (sm : ∀ y ∈ pts E x, degree E y ≤ 5) :
    ∑ y ∈ pts E x, (11/15 - pay 2 E y) ≤ 0 := by
  let Y := pts E x
  let μ := (∑ y ∈ Y, h 2 (degree E y)) / 10
  have n : (pts E x).card = 10 := by rw [pts_card (q := 2) unif lin,dx]
  have avg : ∑ y ∈ pts E x, h 2 (degree E y) = ((pts E x).card : ℚ)*μ := by
    rw [n]
    change (∑ y ∈ Y, h 2 (degree E y)) = _
    unfold μ
    ring
  have low := A_lower (q := 2) unif lin avg
  have upper : (90 : ℚ)*A E x ≤ (T (pts E x) (away E x) : ℚ)^2 +
      60*T (pts E x) (away E x) := by exact_mod_cast triple_upper unif lin free dx
  rw [T_eq lin avg,n] at upper
  rw [n] at low avg
  norm_num at upper low avg
  calc
    _ ≤ ∑ y ∈ pts E x, correction (degree E y) := by
      apply sum_le_sum
      intro y hy
      have up := sm y hy
      obtain ⟨i,hi,yi⟩ := mem_biUnion.mp hy
      have p := degree_minus lin hi yi
      have s := five ⟨degree E y - 1, by omega⟩
      dsimp only at s
      rw [← Nat.cast_add_one,show degree E y - 1 + 1 = degree E y by omega] at s
      simpa only [pay, Nat.cast_ofNat,show (2 : ℚ)+1 = 3 by norm_num] using s
    _ = ∑ y ∈ pts E x, (244/765 * h 2 (degree E y) -
        (1/17) * h 2 (degree E y)^2 - 1012/3825) := by
      apply sum_congr rfl
      intro y _
      unfold correction
      ring
    _ ≤ 0 := by
      rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,avg,sum_const,nsmul_eq_mul,n]
      norm_num
      linarith only [low,upper,sq_nonneg (μ - 6/5)]

end Uniform
