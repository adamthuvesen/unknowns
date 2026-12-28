import four.Support
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin

namespace Petals.Quarter
open Finset Four

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

/-- The excess of a degree over five, with degrees above nine counted as nine. -/
def excess (d : ℕ) : ℤ := (min d 9 : ℕ) - 5

/-- What a set asks from (positive) or receives from (negative) a point of the given degree. -/
def base (d : ℕ) : ℤ :=
  if 10 ≤ d then 144 else [0, -756, -306, -156, -81, -36, -6, 84, 104, 84].getD d 0

/-- The rebate a point of degree d gives for a neighbor of degree e on the same set. -/
def rebate (d e : ℕ) : ℤ :=
  if d = 7 then 15 * excess e else if d = 8 then 20 * excess e
  else if d = 9 ∧ 6 ≤ e then 30 else 0

def charge (E : Finset (Finset V)) (x : V) (e : Finset V) : ℤ :=
  base (degree E x) - ∑ y ∈ e.erase x, rebate (degree E x) (degree E y)

/-- The local statement that the reduction needs. -/
def Sparse (E : Finset (Finset V)) : Prop :=
  ∀ x, (degree E x = 7 → ∑ y ∈ neighbors E x, excess (degree E y) ≤ 32) ∧
    (degree E x = 8 → ∑ y ∈ neighbors E x, excess (degree E y) ≤ 29) ∧
    (degree E x = 9 → ((neighbors E x).filter (6 ≤ degree E ·)).card ≤ 12)

private def total (a b c d e : ℕ) : ℤ :=
  let s (x : ℕ) := base x + rebate x x - rebate x a - rebate x b - rebate x c - rebate x d - rebate x e
  s a + s b + s c + s d + s e

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 0 in
private theorem table : ∀ a : Fin 11, 0 < a.val → ∀ b : Fin 11, a.val ≤ b.val →
    ∀ c : Fin 11, b.val ≤ c.val → ∀ d : Fin 11, c.val ≤ d.val → ∀ e : Fin 11, d.val ≤ e.val →
    (2 ≤ a.val → e.val = 10 → d.val ≤ 5) → total a b c d e ≤ 0 := by
  decide +kernel

private theorem base_min (d : ℕ) : base (min d 10) = base d := by
  rcases le_or_gt 10 d with h | h
  · rw [min_eq_right h]; unfold base; rw [ite_eq_left h]; rfl
  · rw [min_eq_left h.le]

private theorem rebate_min (d e : ℕ) : rebate (min d 10) (min e 10) = rebate d e := by
  have ex : excess (min e 10) = excess e := by unfold excess; congr 2; omega
  have six : 6 ≤ min e 10 ↔ 6 ≤ e := by omega
  have same (k : ℕ) (hk : k < 10) : min d 10 = k ↔ d = k := by omega
  simp only [rebate, ex, six, same 7 (by decide), same 8 (by decide), same 9 (by decide)]

/-- Every set covers what its points ask. -/
theorem edge_balance (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E)
    {e : Finset V} (he : e ∈ E) : ∑ x ∈ e, charge E x e ≤ 0 := by
  let g : Fin 5 ≃ e := (e.equivFinOfCardEq (uniform e he)).symm
  let u : Fin 5 → ℕ := fun i => min (degree E (g i)) 10
  let σ := Tuple.sort u
  let v : Fin 5 → ℕ := u ∘ σ
  have mono : Monotone v := Tuple.monotone_sort u
  have move (F : V → ℤ) : ∑ x ∈ e, F x = ∑ i, F (g (σ i)) := by
    rw [← sum_coe_sort e F, ← Equiv.sum_comp (σ.trans g)]; rfl
  have pos (i : Fin 5) : 0 < v i := by
    have : 0 < degree E (g (σ i)) := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, (g (σ i)).2⟩⟩
    change 0 < min _ 10
    omega
  have small (i : Fin 5) : v i < 11 := by change min _ 10 < 11; omega
  have low : 2 ≤ v 0 → v 4 = 10 → v 3 ≤ 5 := by
    intro h2 h10
    have big : 2*5 ≤ degree E (g (σ 4)) := by change min _ 10 = 10 at h10; omega
    have ne : (g (σ 3) : V) ≠ g (σ 4) := fun h => by
      have := σ.injective (g.injective (Subtype.ext h)); revert this; decide
    have leafless : ∀ z ∈ e, 2 ≤ degree E z := by
      intro z hz
      obtain ⟨i, hi⟩ := (σ.trans g).surjective ⟨z, hz⟩
      have := h2.trans (mono (Fin.zero_le i))
      change 2 ≤ min (degree E ((σ.trans g) i)) 10 at this
      rw [hi] at this
      change 2 ≤ min (degree E z) 10 at this
      omega
    have := low_neighbors (by decide) uniform lin free he leafless (g (σ 4)).2 big (g (σ 3)).2 ne
    change min _ 10 ≤ 5
    omega
  have key := table ⟨v 0, small 0⟩ (pos 0) ⟨v 1, small 1⟩ (mono (by decide)) ⟨v 2, small 2⟩
    (mono (by decide)) ⟨v 3, small 3⟩ (mono (by decide)) ⟨v 4, small 4⟩ (mono (by decide)) low
  have rewriteCharge : ∑ x ∈ e, charge E x e = ∑ x ∈ e, (base (degree E x) +
      rebate (degree E x) (degree E x) - ∑ y ∈ e, rebate (degree E x) (degree E y)) := by
    apply sum_congr rfl
    intro x hx
    unfold charge
    rw [← add_sum_erase e _ hx]; ring
  rw [rewriteCharge, move]
  simp only [move, Fin.sum_univ_five]
  simp only [← base_min (degree E _), ← rebate_min (degree E _) (degree E _)]
  refine le_of_eq_of_le ?_ key
  unfold total
  simp only [v, u, Function.comp]
  ring

/-- Summed over its sets, a point asks for at least what the count needs. -/
theorem point_balance (lin : Linear E) (sparse : Sparse E) (x : V) :
    144 * (degree E x : ℤ) - (if 10 ≤ degree E x then 0 else 900) ≤
      ∑ e ∈ arms E x, charge E x e := by
  have split : ∑ e ∈ arms E x, charge E x e = degree E x * base (degree E x) -
      ∑ y ∈ neighbors E x, rebate (degree E x) (degree E y) := by
    unfold charge neighbors
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_biUnion (arm_pair lin x)]; rfl
  rw [split]
  obtain ⟨h7, h8, h9⟩ := sparse x
  by_cases c7 : degree E x = 7
  · have := h7 c7
    have r (e : ℕ) : rebate 7 e = 15 * excess e := by simp [rebate]
    simp only [c7, r, ← mul_sum]
    norm_num [base]
    linarith
  by_cases c8 : degree E x = 8
  · have := h8 c8
    have r (e : ℕ) : rebate 8 e = 20 * excess e := by simp [rebate]
    simp only [c8, r, ← mul_sum]
    norm_num [base]
    linarith
  by_cases c9 : degree E x = 9
  · have c : (((neighbors E x).filter (6 ≤ degree E ·)).card : ℤ) ≤ 12 := by exact_mod_cast h9 c9
    have r (e : ℕ) : rebate 9 e = if 6 ≤ e then 30 else 0 := by simp [rebate]
    simp only [c9, r, ← sum_filter, sum_const, nsmul_eq_mul]
    norm_num [base]
    linarith
  have zero : ∑ y ∈ neighbors E x, rebate (degree E x) (degree E y) = 0 :=
    sum_eq_zero fun y _ => by simp [rebate, c7, c8, c9]
  rw [zero, sub_zero]
  by_cases h : 10 ≤ degree E x
  · rw [ite_eq_left h, base, ite_eq_left h]; linarith
  · rw [ite_eq_right h]
    generalize degree E x = d at *
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

variable [Fintype V]

/-- If the local statement holds, then 4m ≤ 5(n − s), where s counts the points in at least
ten sets. -/
theorem quarter_of_sparse (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E)
    (sparse : Sparse E) : 4*E.card ≤ 5*(Fintype.card V - highCount E 5) := by
  have swap (F : V → Finset V → ℤ) : ∑ e ∈ E, ∑ x ∈ e, F x e = ∑ x, ∑ e ∈ arms E x, F x e := by
    simp only [arms, sum_filter]
    rw [sum_comm (s := univ)]
    simp only [sum_ite_mem, univ_inter]
  have edges : ∑ e ∈ E, ∑ x ∈ e, charge E x e ≤ 0 :=
    sum_nonpos fun e he => edge_balance uniform lin free he
  have points := sum_le_sum fun x (_ : x ∈ univ) => point_balance lin sparse x
  rw [← swap] at points
  have degrees : ∑ x, (degree E x : ℤ) = 5 * E.card := by
    have := swap fun _ _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [show ∑ x, (degree E x : ℤ) = ∑ x, ((arms E x).card : ℤ) from rfl, ← this,
      sum_congr rfl fun e he => by rw [uniform e he], sum_const, nsmul_eq_mul]
    push_cast; ring
  have partition := card_filter_add_card_filter_not (s := univ) (fun x => 2*5 ≤ degree E x)
  rw [card_univ] at partition
  rw [sum_sub_distrib, ← mul_sum, degrees, sum_ite, sum_const_zero, zero_add, sum_const,
    nsmul_eq_mul] at points
  unfold highCount
  have fin := points.trans edges
  change 144 * (5 * (E.card : ℤ)) - ((univ.filter fun x => ¬ 2*5 ≤ degree E x).card : ℤ) * 900 ≤ 0 at fin
  omega

end Petals.Quarter
