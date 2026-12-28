import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Petals.Quarter
open Finset

/-- A kernel that is a nonnegative combination of squares. -/
def Gram {α : Type} (K : α → α → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℚ) (φ : ι → α → ℚ), (∀ i, 0 ≤ w i) ∧
    ∀ a b, K a b = ∑ i, w i * (φ i a * φ i b)

namespace Gram
variable {α β κ : Type} {K L : α → α → ℚ}

theorem nonneg {γ : Type*} (h : Gram K) (s : Finset γ) (v : γ → α) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, K (v a) (v b) := by
  obtain ⟨ι, _, w, φ, hw, e⟩ := h
  have : ∑ a ∈ s, ∑ b ∈ s, K (v a) (v b) = ∑ i, w i * (∑ a ∈ s, φ i (v a))^2 := by
    simp only [e]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun a _ => by rw [mul_sum]
  rw [this]
  exact sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem zero : Gram fun _ _ : α => 0 :=
  ⟨Empty, inferInstance, fun _ => 1, fun _ _ => 1, fun _ => zero_le_one, fun _ _ => by simp⟩

theorem add (h : Gram K) (h' : Gram L) : Gram fun a b => K a b + L a b := by
  obtain ⟨ι, _, w, φ, hw, e⟩ := h
  obtain ⟨ι', _, w', φ', hw', e'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim w w', Sum.elim φ φ', by rintro (i | i) <;> simp [hw, hw'],
    fun a b => by simp [e, e']⟩

theorem mul (h : Gram K) (h' : Gram L) : Gram fun a b => K a b * L a b := by
  obtain ⟨ι, _, w, φ, hw, e⟩ := h
  obtain ⟨ι', _, w', φ', hw', e'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun i => w i.1 * w' i.2, fun i a => φ i.1 a * φ' i.2 a,
    fun i => mul_nonneg (hw _) (hw' _), fun a b => ?_⟩
  beta_reduce
  rw [e, e', sum_mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem comp (h : Gram K) (f : β → α) : Gram fun a b => K (f a) (f b) := by
  obtain ⟨ι, _, w, φ, hw, e⟩ := h
  exact ⟨ι, inferInstance, w, fun i a => φ i (f a), hw, fun a b => e _ _⟩

theorem sum (s : Finset κ) {K : κ → α → α → ℚ} (h : ∀ k ∈ s, Gram (K k)) :
    Gram fun a b => ∑ k ∈ s, K k a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Summing out a finite label keeps a kernel of this form. -/
theorem contract [Fintype κ] {K : α × κ → α × κ → ℚ} (h : Gram K) :
    Gram fun a b => ∑ c, ∑ d, K (a, c) (b, d) := by
  obtain ⟨ι, _, w, φ, hw, e⟩ := h
  refine ⟨ι, inferInstance, w, fun i a => ∑ c, φ i (a, c), hw, fun a b => ?_⟩
  simp only [e]
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul_sum, mul_sum]
  exact sum_congr rfl fun c _ => by rw [mul_sum]

/-- The centered kernel n ∑ uv − ∑ u ∑ v. -/
theorem center [Fintype κ] (s : Finset κ) (u : κ → α → ℚ) :
    Gram fun a b => s.card * ∑ i ∈ s, u i a * u i b - (∑ i ∈ s, u i a) * ∑ i ∈ s, u i b := by
  classical
  refine ⟨κ × κ, inferInstance, fun p => if p.1 ∈ s ∧ p.2 ∈ s then 1/2 else 0,
    fun p a => u p.1 a - u p.2 a, fun p => by beta_reduce; split_ifs <;> norm_num, fun a b => ?_⟩
  have e : ∑ i ∈ s, ∑ j ∈ s, (u i a - u j a) * (u i b - u j b) =
      2 * (s.card * ∑ i ∈ s, u i a * u i b - (∑ i ∈ s, u i a) * ∑ i ∈ s, u i b) := by
    have (i j : κ) : (u i a - u j a) * (u i b - u j b) =
        u i a * u i b - u i a * u j b - u j a * u i b + u j a * u j b := by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← sum_mul]
    ring
  have e' : ∑ p : κ × κ, (if p.1 ∈ s ∧ p.2 ∈ s then (1/2 : ℚ) else 0) *
      ((u p.1 a - u p.2 a) * (u p.1 b - u p.2 b)) =
      1/2 * ∑ i ∈ s, ∑ j ∈ s, (u i a - u j a) * (u i b - u j b) := by
    rw [Fintype.sum_prod_type]
    simp only [ite_and, ite_mul, zero_mul, mul_sum]
    simp
  beta_reduce
  rw [e', e]; ring

end Gram
end Petals.Quarter
