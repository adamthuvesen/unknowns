import uniform.Estimate
import uniform.Scalar
namespace Uniform
open Finset Petals
variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V}
    {q : ℕ} {e i f g : Finset V}
set_option maxHeartbeats 1500000

variable {O : Finset (Finset V)} {S : Finset V}
/-- Every exceptional line has just one point outside S, and its other
points have degree at most q+1. -/
structure Partition (q : ℕ) (E O : Finset (Finset V)) (S : Finset V) : Prop where
  sub : O ⊆ E
  bounded : ∀ x ∈ S, degree E x ≤ 2*q+1
  ordinary : ∀ e ∈ O, e ⊆ S
  other : ∀ e ∈ E, e ∉ O → ∃ a ∈ e, a ∉ S ∧ ∀ x ∈ e.erase a, x ∈ S ∧ degree E x ≤ q+1

theorem Partition.sub_arms (P : Partition q E O S) (hx : x ∈ S)
    (big : q+3 ≤ degree E x) : arms O x = arms E x := by
  apply Subset.antisymm (filter_subset_filter _ P.sub)
  intro e he
  obtain ⟨ee,xe⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨?_,xe⟩
  by_contra no
  obtain ⟨a,_,as,low⟩ := P.other e ee no
  have lt := (low x (mem_erase.mpr ⟨fun eq => as (eq ▸ hx),xe⟩)).2
  omega

theorem pts_symm (E : Finset (Finset V)) (x y : V) :
    y ∈ pts E x ↔ x ∈ pts E y := by
  simp only [pts, mem_biUnion,arms,mem_filter,mem_erase]
  constructor
  · rintro ⟨i,⟨ei,xi⟩,yx,yi⟩
    exact ⟨i,⟨ei,yi⟩,yx.symm,xi⟩
  · rintro ⟨i,⟨ei,yi⟩,xy,xi⟩
    exact ⟨i,⟨ei,xi⟩,xy.symm,yi⟩

theorem Partition.pts_sub (P : Partition q E O S) (x : V) : pts O x ⊆ S := by
  intro y hy
  obtain ⟨i,hi,yi⟩ := mem_biUnion.mp hy
  exact P.ordinary _ (mem_filter.mp hi).1 (mem_of_mem_erase yi)

theorem pts_flip (E : Finset (Finset V)) (S : Finset V) (sub : ∀ x, pts E x ⊆ S) (w : V → ℚ) :
    ∑ x ∈ S, ∑ y ∈ pts E x, w y = ∑ x ∈ S, ((pts E x).card : ℚ) * w x := by
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, if x ∈ pts E y then w y else 0 := by
      apply sum_congr rfl
      intro x _
      simp_rw [← pts_symm E x]
      rw [sum_ite_mem,inter_eq_right.mpr (sub x)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub x),sum_const,nsmul_eq_mul]

theorem local_all (hq : 4 ≤ q) (unif : ∀ i ∈ E, i.card = q+1)
    (lin : Linear E) (free : CrownFree E) (P : Partition q E O S) (hx : x ∈ S) :
    ∑ y ∈ pts O x, charge q (degree E y) ≤ ((pts O x).card : ℚ)*cost q (degree E x) := by
  by_cases big : q+3 ≤ degree E x
  · have eq : pts O x = pts E x := by rw [pts,pts,P.sub_arms hx big]
    rw [eq]
    apply local_estimate hq unif lin free big (P.bounded x hx)
    intro y hy
    exact P.bounded y (P.pts_sub x (eq.symm ▸ hy))
  · calc
      _ ≤ ∑ _ ∈ pts O x, cost q (degree E x) := by
        apply sum_le_sum
        intro y hy
        exact small_charge hq (lt_of_not_ge big) (P.bounded y (P.pts_sub x hy))
      _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem averageG (hq : 4 ≤ q) (unif : ∀ i ∈ E, i.card = q+1)
    (lin : Linear E) (free : CrownFree E) (P : Partition q E O S) :
    ∑ x ∈ S, (degree O x : ℚ)*G q (degree E x) ≤ 0 := by
  have law := sum_le_sum (s := S) fun _ hx => local_all hq unif lin free P hx
  rw [pts_flip O S P.pts_sub] at law
  have u : ∀ i ∈ O, i.card = q+1 := fun i hi => unif i (P.sub hi)
  have l : Linear O := fun a ha b hb => lin a (P.sub ha) b (P.sub hb)
  simp only [pts_card u l,Nat.cast_mul] at law
  have qp : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  apply (mul_le_mul_iff_right₀ qp).mp
  rw [mul_zero,mul_sum]
  have eq (x : V) : (q : ℚ)*((degree O x : ℚ)*G q (degree E x)) =
      (degree O x : ℚ)*q*charge q (degree E x) - (degree O x : ℚ)*q*cost q (degree E x) := by
    unfold G; ring
  simp only [eq,sum_sub_distrib]
  exact sub_nonpos.mpr law

theorem inc_sum (E : Finset (Finset V)) (S : Finset V) (w : V → ℚ) :
    ∑ e ∈ E, ∑ x ∈ S ∩ e, w x = ∑ x ∈ S, (degree E x : ℚ)*w x := by
  simp_rw [← sum_ite_mem]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem degree_ge (he : e ∈ E) (hx : x ∈ e) : 1 ≤ degree E x :=
  one_le_card.mpr ⟨e,mem_filter.mpr ⟨he,hx⟩⟩

def pay (q : ℕ) (E : Finset (Finset V)) (x : V) : ℚ := ((q : ℚ)+1)/degree E x

theorem pay_ordinary (hq : 4 ≤ q) (unif : ∀ i ∈ E, i.card = q+1)
    (lin : Linear E) (free : CrownFree E) (P : Partition q E O S) :
    (O.card : ℚ)*((q : ℚ)+1)*(2/3) ≤ ∑ e ∈ O, ∑ x ∈ S ∩ e, pay q E x := by
  obtain ⟨c,cp,sc⟩ := scalar hq
  have law := averageG hq unif lin free P
  rw [← inc_sum O S (fun x => G q (degree E x))] at law
  have le : ∑ _e ∈ O, (((q : ℚ)+1)*(2/3)) ≤
      ∑ e ∈ O, ∑ x ∈ S ∩ e, (pay q E x + c * G q (degree E x)) := by
    apply sum_le_sum
    intro e he
    rw [inter_eq_right.mpr (P.ordinary _ he)]
    calc
      _ = ∑ _ ∈ e, (2/3 : ℚ) := by
        rw [sum_const,nsmul_eq_mul,unif _ (P.sub he),Nat.cast_add_one]
      _ ≤ _ := sum_le_sum fun x hx => sc _ (degree_ge (P.sub he) hx)
        (P.bounded x (P.ordinary _ he hx))
  rw [sum_const,nsmul_eq_mul] at le
  simp only [sum_add_distrib,← mul_sum] at le
  linarith only [le,mul_nonpos_of_nonneg_of_nonpos cp law]

theorem pay_special (hq : 2 ≤ q) (unif : ∀ i ∈ E, i.card = q+1)
    (P : Partition q E O S) (he : e ∈ E) (hn : e ∉ O) :
    ((q : ℚ)+1)*(2/3) ≤ ∑ x ∈ S ∩ e, pay q E x := by
  obtain ⟨a,ae,as,low⟩ := P.other e he hn
  have eq : S ∩ e = e.erase a := by
    ext x
    exact ⟨fun hx => mem_erase.mpr ⟨fun e => as (e ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩,
      fun hx => mem_inter.mpr ⟨(low x hx).1,mem_of_mem_erase hx⟩⟩
  rw [eq]
  calc
    _ ≤ ∑ _ ∈ e.erase a, (1 : ℚ) := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem ae,unif _ he,Nat.add_sub_cancel]
      linarith only [show (2 : ℚ) ≤ q by exact_mod_cast hq]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      have pos : 0 < (degree E x : ℚ) := by
        exact_mod_cast degree_ge he (mem_of_mem_erase hx)
      unfold pay
      apply (le_div_iff₀ pos).mpr
      rw [one_mul]
      exact_mod_cast (low x hx).2

theorem partition_bound (hq : 2 ≤ q) (unif : ∀ i ∈ E, i.card = q+1)
    (P : Partition q E O S)
    (ordinary : (O.card : ℚ)*((q : ℚ)+1)*(2/3) ≤ ∑ e ∈ O, ∑ x ∈ S ∩ e, pay q E x) :
    2 * E.card ≤ 3 * S.card := by
  have eq : ∑ e ∈ E, ∑ x ∈ S ∩ e, pay q E x =
      (∑ e ∈ O, ∑ x ∈ S ∩ e, pay q E x) +
      (∑ e ∈ E \ O, ∑ x ∈ S ∩ e, pay q E x) := by
    rw [add_comm,sum_sdiff P.sub]
  have payall : (∑ e ∈ E, ∑ x ∈ S ∩ e, pay q E x) ≤ (S.card : ℚ)*((q : ℚ)+1) := by
    rw [inc_sum]
    calc
      _ ≤ ∑ _ ∈ S, ((q : ℚ)+1) := by
        apply sum_le_sum
        intro x _
        unfold pay
        by_cases z : (degree E x : ℚ) = 0
        · rw [z,zero_mul]; positivity
        · rw [mul_div_cancel₀ _ z]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have special : ∑ _ ∈ E \ O, (((q : ℚ)+1)*(2/3)) ≤
      ∑ e ∈ E \ O, ∑ x ∈ S ∩ e, pay q E x := by
    apply sum_le_sum
    intro e he
    exact pay_special hq unif P (mem_sdiff.mp he).1 (mem_sdiff.mp he).2
  rw [sum_const,nsmul_eq_mul] at special
  rw [eq] at payall
  have count : ((E \ O).card : ℚ) + O.card = E.card := by
    exact_mod_cast card_sdiff_add_card_eq_card P.sub
  have result : (2 : ℚ)*E.card ≤ 3*S.card := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℚ) < q+1 by positivity)).mp
    linarith only [special,payall,ordinary,
      congrArg (fun z : ℚ => z*(q+1)) count]
  exact_mod_cast result
end Uniform
