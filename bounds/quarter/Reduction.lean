import four.Support
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin

namespace Petals.Quarter
open Finset Four

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

/-- A degree up to five counts d − 5 for its neighbors. -/
def low (d : ℕ) : ℤ := if d ≤ 5 then d - 5 else 0

/-- A degree above five counts d − 5, with degrees above eight counted as eight. -/
def high (d : ℕ) : ℤ := if d ≤ 5 then 0 else (min d 8 : ℕ) - 5

def rich (d : ℕ) : ℤ := if d ≤ 5 then 0 else 1

/-- The load of a group of points from the sums of low, rich and high. The high part counts only
for two or more rich points. A group without a rich point gets b. -/
def combine (b l r h : ℤ) : ℤ := l + if r = 0 then b else if r = 1 then 0 else h

def load (E : Finset (Finset V)) (b : ℤ) (L : Finset V) : ℤ :=
  combine b (∑ y ∈ L, low (degree E y)) (∑ y ∈ L, rich (degree E y)) (∑ y ∈ L, high (degree E y))

/-- What a set asks from (positive) or receives from (negative) a point of the given degree. -/
def base (d : ℕ) : ℤ :=
  if 10 ≤ d then 288 else [0, -1512, -612, -312, -162, -72, -12, 108, 108, 168].getD d 0

/-- The rebate of a point of degree d, from the sums over the other points of the set. -/
def rebate (d : ℕ) (l r h : ℤ) : ℤ :=
  if d = 7 then 18 * combine (-10) l r h else if d = 8 then 15 * combine (-12) l r h
  else if d = 9 then 60 * r else 0

def charge (E : Finset (Finset V)) (x : V) (e : Finset V) : ℤ :=
  base (degree E x) - rebate (degree E x) (∑ y ∈ e.erase x, low (degree E y))
    (∑ y ∈ e.erase x, rich (degree E y)) (∑ y ∈ e.erase x, high (degree E y))

/-- The local statement that the reduction needs. -/
def Sparse (E : Finset (Finset V)) : Prop :=
  ∀ x, (degree E x = 7 → ∑ e ∈ arms E x, load E (-10) (e.erase x) ≤ 30) ∧
    (degree E x = 8 → ∑ e ∈ arms E x, load E (-12) (e.erase x) ≤ 24) ∧
    (degree E x = 9 → ((neighbors E x).filter (6 ≤ degree E ·)).card ≤ 12)

private def total (a b c d e : ℕ) : ℤ :=
  let s (x : ℕ) := base x - rebate x (low a + low b + low c + low d + low e - low x)
    (rich a + rich b + rich c + rich d + rich e - rich x)
    (high a + high b + high c + high d + high e - high x)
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

private theorem low_min (d : ℕ) : low (min d 10) = low d := by
  unfold low
  by_cases h : d ≤ 5
  · rw [min_eq_left (by omega : d ≤ 10)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

private theorem rich_min (d : ℕ) : rich (min d 10) = rich d := by
  have : min d 10 ≤ 5 ↔ d ≤ 5 := by omega
  simp only [rich, this]

private theorem high_min (d : ℕ) : high (min d 10) = high d := by
  have : min d 10 ≤ 5 ↔ d ≤ 5 := by omega
  have e : min (min d 10) 8 = min d 8 := by omega
  simp only [high, this, e]

private theorem rebate_min (d : ℕ) (l r h : ℤ) : rebate (min d 10) l r h = rebate d l r h := by
  have same (k : ℕ) (hk : k < 10) : min d 10 = k ↔ d = k := by omega
  simp only [rebate, same 7 (by decide), same 8 (by decide), same 9 (by decide)]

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
  have capped : 2 ≤ v 0 → v 4 = 10 → v 3 ≤ 5 := by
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
    (mono (by decide)) ⟨v 3, small 3⟩ (mono (by decide)) ⟨v 4, small 4⟩ (mono (by decide)) capped
  have rest (F : ℕ → ℤ) {x : V} (hx : x ∈ e) :
      ∑ y ∈ e.erase x, F (degree E y) = ∑ y ∈ e, F (degree E y) - F (degree E x) :=
    eq_sub_of_add_eq (sum_erase_add e _ hx)
  have rewriteCharge : ∑ x ∈ e, charge E x e = ∑ x ∈ e, (base (degree E x) -
      rebate (degree E x) (∑ y ∈ e, low (degree E y) - low (degree E x))
        (∑ y ∈ e, rich (degree E y) - rich (degree E x))
        (∑ y ∈ e, high (degree E y) - high (degree E x))) :=
    sum_congr rfl fun x hx => by rw [charge, rest low hx, rest rich hx, rest high hx]
  rw [rewriteCharge, move]
  simp only [move, Fin.sum_univ_five]
  simp only [← base_min (degree E _), ← rebate_min (degree E _), ← low_min (degree E _),
    ← rich_min (degree E _), ← high_min (degree E _)]
  exact key

/-- Summed over its sets, a point asks for at least what the count needs. -/
theorem point_balance (lin : Linear E) (sparse : Sparse E) (x : V) :
    288 * (degree E x : ℤ) - (if 10 ≤ degree E x then 0 else 1800) ≤
      ∑ e ∈ arms E x, charge E x e := by
  have split : ∑ e ∈ arms E x, charge E x e = degree E x * base (degree E x) -
      ∑ e ∈ arms E x, rebate (degree E x) (∑ y ∈ e.erase x, low (degree E y))
        (∑ y ∈ e.erase x, rich (degree E y)) (∑ y ∈ e.erase x, high (degree E y)) := by
    unfold charge
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; rfl
  rw [split]
  obtain ⟨h7, h8, h9⟩ := sparse x
  by_cases c7 : degree E x = 7
  · have := h7 c7
    simp only [load] at this
    simp only [c7, rebate, ite_true, ← mul_sum]
    norm_num [base]
    linarith
  by_cases c8 : degree E x = 8
  · have := h8 c8
    simp only [load] at this
    simp only [c8, rebate, show ¬ 8 = 7 by decide, ite_false, ite_true, ← mul_sum]
    norm_num [base]
    linarith
  by_cases c9 : degree E x = 9
  · have c : (((neighbors E x).filter (6 ≤ degree E ·)).card : ℤ) ≤ 12 := by exact_mod_cast h9 c9
    have r : ∑ e ∈ arms E x, ∑ y ∈ e.erase x, rich (degree E y) =
        ((neighbors E x).filter (6 ≤ degree E ·)).card := by
      rw [card_filter, neighbors, sum_biUnion (arm_pair lin x)]
      push_cast
      exact sum_congr rfl fun e _ => sum_congr rfl fun y _ => by
        unfold rich; split_ifs <;> first | rfl | omega
    simp only [c9, rebate, show ¬ 9 = 7 by decide, show ¬ 9 = 8 by decide, ite_false, ite_true,
      ← mul_sum, r]
    norm_num [base]
    linarith
  have zero : ∑ e ∈ arms E x, rebate (degree E x) (∑ y ∈ e.erase x, low (degree E y))
      (∑ y ∈ e.erase x, rich (degree E y)) (∑ y ∈ e.erase x, high (degree E y)) = 0 :=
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
  change 288 * (5 * (E.card : ℤ)) - ((univ.filter fun x => ¬ 2*5 ≤ degree E x).card : ℤ) * 1800 ≤ 0 at fin
  omega

end Petals.Quarter
