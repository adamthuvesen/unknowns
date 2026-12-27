import five.Columns
import five.Moment
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Petals.Five
open Finset Four

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x : V}

/-- A point outside the groups pays at most a fixed charge per kept edge. -/
private theorem exterior (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E)
    (active : Active (degree E x)) {y : V} (out : y ∉ neighbors E x) :
    ∑ f ∈ arms (kept E x) y, ∑ g ∈ arms (kept E x) y, kernel E x f g ≤
      ∑ _f ∈ arms (kept E x) y, outside (degree E x) := by
  let A := arms (kept E x) y
  have sub : A ⊆ kept E x := local_sub E x y
  have few (f : Finset V) (hf : f ∈ A) : meets E x f ≤ 4 := by
    obtain ⟨hk, hy⟩ := mem_filter.mp hf
    have : f ∩ neighbors E x ⊆ f.erase y := fun z hz =>
      mem_erase.mpr ⟨fun e => out (e ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩
    have := card_le_card this
    rwa [card_erase_of_mem hy, uniform f (kept_facts hk).1] at this
  have five : kind E x A 5 = 0 := by
    unfold kind
    rw [card_eq_zero, filter_eq_empty_iff]
    intro f hf eq
    have := few f hf
    omega
  have range (i : Finset V) (hi : i ∈ arms E x) :
      t E x y - 4 ≤ p E x y i ∧ p E x y i ≤ t E x y := by
    obtain ⟨a, b⟩ := group_hits uniform lin hi
      (fun hy => out (mem_biUnion.mpr ⟨i, hi, hy⟩))
    exact ⟨Nat.sub_le_iff_le_add.mpr b, a⟩
  have squares := chord (arms E x) (p E x y) _ _ range
  have bot := card_nsmul_le_sum (arms E x) (p E x y) _ fun i hi => (range i hi).1
  obtain ⟨count, total⟩ := kind_counts uniform lin active sub
  change _ = t E x y at count
  change ∑ i ∈ arms E x, p E x y i = _ at total
  have size : (arms E x).card = degree E x := rfl
  rw [five] at count total
  rw [size, total] at squares
  rw [size, total, Nat.nsmul_eq_mul] at bot
  rw [kernel_sum uniform active sub, five, sum_const, nsmul_eq_mul]
  change scale _ * ∑ i ∈ arms E x, (p E x y i : ℤ)^2 - _ ≤ (t E x y : ℤ) * _
  have first (h : 8 ≤ degree E x) : kind E x A 3 = 0 := kind_zero A sub (by omega)
  by_cases nine : degree E x = 9
  · have second : kind E x A 4 = 0 := kind_zero A sub (by omega)
    have none : t E x y = 0 := by rw [← count, first (by omega), second]
    have zero (i : Finset V) (hi : i ∈ arms E x) : (p E x y i : ℤ)^2 = 0 := by
      have := (range i hi).2
      rw [none] at this
      simp [Nat.eq_zero_of_le_zero this]
    rw [sum_congr rfl zero, none, first (by omega), second]
    simp [slackPart]
  · have ends : 7 ≤ degree E x ∧ degree E x ≤ 8 := by unfold Active at active; omega
    have big : t E x y ≤ 12 := by
      rw [← count] at bot ⊢
      unfold missed at bot
      rcases active with h | h | h <;> rw [h] at bot first <;> omega
    have table := checkOutside ⟨degree E x - 7, by omega⟩ ⟨kind E x A 3, by omega⟩
      (fun h => first (by dsimp only at h; omega)) ⟨kind E x A 4, by omega⟩
    simp only [Nat.sub_add_cancel ends.1] at table
    rw [add_zero] at count
    rw [count] at table
    have table := table bot
    have pos : 0 ≤ scale (degree E x) := by unfold scale; split <;> decide
    have := mul_le_mul_of_nonneg_left squares pos
    linarith only [table, this]

/-- Complete the square in the number of misses, or in a weighted count of the
kept edges when the degree is seven. -/
private theorem numeric (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E)
    (active : Active (degree E x)) :
    (∑ f ∈ kept E x, ((meets E x f : ℤ) * reward (degree E x) (meets E x f) +
        (5 - meets E x f) * outside (degree E x) - 4 * kernel E x f f)) -
      ∑ f ∈ kept E x, ∑ g ∈ kept E x, kernel E x f g ≤ degree E x * quota (degree E x) := by
  let K := kept E x
  have range (f : Finset V) (hf : f ∈ K) : meets E x f ≤ 5 ∧ degree E x ≤ meets E x f + 4 ∧
      (joint E x f f : ℤ) = degree E x - meets E x f := by
    have := joint_self lin hf
    exact ⟨meets_le uniform hf, (kept_facts hf).2.2, by omega⟩
  have moment := joint_sum E x K
  have first := miss_sum lin (Subset.refl K)
  rcases active with seven | rest
  · let σ (f : Finset V) : ℤ := if meets E x f = 5 then 2 else 3
    have diag : ∑ f ∈ K, ((meets E x f : ℤ) * reward (degree E x) (meets E x f) +
        (5 - meets E x f) * outside (degree E x) - 4 * kernel E x f f) ≤
        ∑ f ∈ K, 154 * σ f := by
      apply sum_le_sum
      intro f hf
      obtain ⟨up, lo, j⟩ := range f hf
      unfold kernel
      rw [j, seven] at *
      have : meets E x f = 3 ∨ meets E x f = 4 ∨ meets E x f = 5 := by omega
      rcases this with h | h | h <;> simp [h, σ, reward, outside, scale, slack]
    have pairs : ∑ f ∈ K, ∑ g ∈ K, kernel E x f g =
        7 * ∑ f ∈ K, ∑ g ∈ K, (joint E x f g : ℤ) -
        ((∑ f ∈ K, ((degree E x : ℤ) - meets E x f))^2 - (∑ f ∈ K, σ f)^2) := by
      rw [sq, sq, sum_mul_sum, sum_mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro f hf
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro g hg
      obtain ⟨up, lo, _⟩ := range f hf
      obtain ⟨up', lo', _⟩ := range g hg
      unfold kernel
      rw [seven] at *
      have a : meets E x f = 3 ∨ meets E x f = 4 ∨ meets E x f = 5 := by omega
      have b : meets E x g = 3 ∨ meets E x g = 4 ∨ meets E x g = 5 := by omega
      rcases a with h | h | h <;> rcases b with h' | h' | h' <;>
        simp [h, h', σ, scale, slack]
    have cauchy := sum_mul_sq_le_sq_mul_sq (arms E x) (fun _ => 1) (fun i => (misses K i : ℤ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cauchy
    have size : ((arms E x).card : ℤ) = 7 := by exact_mod_cast seven
    rw [size, first, ← moment] at cauchy
    rw [← mul_sum] at diag
    have right : (degree E x : ℤ) * quota (degree E x) = 5929 := by rw [seven]; rfl
    rw [pairs, right]
    have := sq_nonneg (∑ f ∈ K, σ f - 77)
    linarith only [diag, cauchy, this]
  · have simple (a q : ℤ) (one : scale (degree E x) = 1) (flat : ∀ k l, slack (degree E x) k l = 0)
        (line : ∀ f ∈ K, (meets E x f : ℤ) * reward (degree E x) (meets E x f) +
          (5 - meets E x f) * outside (degree E x) ≤ (a+4) * (degree E x - meets E x f))
        (best : ∀ b : ℤ, a*b - b^2 ≤ q) :
        (∑ f ∈ K, ((meets E x f : ℤ) * reward (degree E x) (meets E x f) +
          (5 - meets E x f) * outside (degree E x) - 4 * kernel E x f f)) -
        ∑ f ∈ K, ∑ g ∈ K, kernel E x f g ≤ degree E x * q := by
      have eq (f g : Finset V) : kernel E x f g = joint E x f g := by
        unfold kernel; rw [one, flat]; ring
      simp_rw [eq]
      have bound : ∑ f ∈ K, ((meets E x f : ℤ) * reward (degree E x) (meets E x f) +
          (5 - meets E x f) * outside (degree E x) - 4 * (joint E x f f : ℤ)) ≤
          ∑ f ∈ K, a * ((degree E x : ℤ) - meets E x f) := by
        apply sum_le_sum
        intro f hf
        rw [(range f hf).2.2]
        linarith only [line f hf]
      rw [← mul_sum, ← first] at bound
      have each := sum_le_sum fun i (_ : i ∈ arms E x) => best (misses K i)
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at each
      change _ ≤ (degree E x : ℤ) * q at each
      rw [moment]
      linarith only [bound, each]
    rcases rest with h | h
    · refine simple 26 _ (by simp [h, scale]) (by simp [h, slack]) ?_ ?_
      · intro f hf
        obtain ⟨up, lo, _⟩ := range f hf
        rw [h] at *
        have : meets E x f = 4 ∨ meets E x f = 5 := by omega
        rcases this with h | h <;> simp [h, reward, outside]
      · intro b
        rw [h]
        change _ ≤ 169
        linarith only [sq_nonneg (b - 13)]
    · refine simple 31 _ (by simp [h, scale]) (by simp [h, slack]) ?_ ?_
      · intro f hf
        obtain ⟨up, lo, _⟩ := range f hf
        rw [h] at *
        have : meets E x f = 5 := by omega
        simp [this, reward, outside]
      · intro b
        rw [h]
        change _ ≤ 240
        have : 0 ≤ (b - 15) * (b - 16) := by
          by_cases hb : b ≤ 15
          · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          · exact Int.mul_nonneg (by omega) (by omega)
        linarith only [this]

theorem upper [Fintype V] (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E)
    (active : Active (degree E x)) :
    ∑ y ∈ neighbors E x, cost E x y ≤ (degree E x : ℤ) * quota (degree E x) := by
  let K := kept E x
  let N := neighbors E x
  let q (y : V) := ∑ f ∈ arms K y, ∑ g ∈ arms K y, kernel E x f g
  have sub : K ⊆ E := filter_subset _ _
  have moment := pair_moment (fun f hf => uniform f (sub hf))
    (fun _ h _ g => lin _ (sub h) _ (sub g)) (kernel E x)
    (fun _ hf _ hg => kernel_apart lin free active hf hg)
  have away : ∑ y ∈ Nᶜ, q y ≤ ∑ y ∈ Nᶜ, ∑ _f ∈ arms K y, outside (degree E x) :=
    sum_le_sum fun y hy => exterior uniform lin active (mem_compl.mp hy)
  have split := sum_add_sum_compl N q
  have parts (f : Finset V) (hf : f ∈ K) : ((f ∩ Nᶜ).card : ℤ) = 5 - meets E x f := by
    have := card_sdiff_add_card_inter f N
    rw [uniform f (sub hf), sdiff_eq_inter_compl] at this
    change _ + meets E x f = 5 at this
    omega
  rw [incidence, sum_congr (s₁ := K) rfl (fun f hf => by rw [parts f hf])] at away
  have near := incidence K N (fun f => reward (degree E x) (meets E x f))
  have total := numeric uniform lin active
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum] at total
  unfold cost
  rw [sum_sub_distrib]
  change ∑ y ∈ N, ∑ f ∈ arms K y, reward _ (meets E x f) - ∑ y ∈ N, q y ≤ _
  rw [near]
  change _ ≤ ∑ y, q y at moment
  change ∑ f ∈ K, (meets E x f : ℤ) * _ - _ ≤ _
  push_cast at moment
  linarith only [away, split, moment, total]

end Petals.Five
