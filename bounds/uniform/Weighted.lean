import crown.Petals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Uniform
open Finset
variable {V : Type*} [DecidableEq V] (Y : Finset V) (E : Finset (Finset V))

def k (f : Finset V) := (Y ∩ f).card
def T := ∑ f ∈ E, k Y f
def L := ∑ f ∈ E, k Y f ^ 2
def B := ∑ f ∈ E, ∑ g ∈ E, if Disjoint f g then k Y f * k Y g else 0
def entry (y : V) (f : Finset V) := if y ∈ f then k Y f else 0
def mass (y : V) := ∑ f ∈ E, entry Y y f

theorem total : ∑ y ∈ Y, mass Y E y = L Y E := by
  unfold mass L entry
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, Nat.cast_id, sq]
  rfl

theorem pairCount (f g : Finset V) :
    ∑ y ∈ Y, entry Y y f * entry Y y g =
    (Y ∩ (f ∩ g)).card * (k Y f * k Y g) := by
  calc
    _ = ∑ y ∈ Y, if y ∈ f ∩ g then k Y f * k Y g else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases a : y ∈ f <;> by_cases b : y ∈ g <;> simp [entry,a,b]
    _ = _ := by rw [sum_ite_mem, sum_const, nsmul_eq_mul, Nat.cast_id]

theorem squareBound {q : ℕ} (size : ∀ f ∈ E, f.card ≤ q+1)
    (lin : Petals.Linear E) :
    B Y E + ∑ y ∈ Y, mass Y E y ^ 2 ≤ T Y E ^ 2 + q * L Y E := by
  have squares : ∑ y ∈ Y, mass Y E y ^ 2 =
      ∑ f ∈ E, ∑ g ∈ E, ∑ y ∈ Y, entry Y y f * entry Y y g := by
    simp only [mass, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have diag : q * L Y E =
      ∑ f ∈ E, ∑ g ∈ E, if f = g then q * k Y f ^ 2 else 0 := by
    unfold L
    rw [mul_sum]
    exact sum_congr rfl fun f hf => by simp [hf]
  rw [squares, diag]
  unfold T B
  rw [sq, sum_mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro f hf
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro g hg
  rw [pairCount]
  by_cases e : f = g
  · subst g
    by_cases empty : f = ∅
    · simp [empty,k]
    have nd : ¬ Disjoint f f := by simpa [disjoint_iff_inter_eq_empty] using empty
    have le : k Y f ≤ q+1 := (card_le_card inter_subset_right).trans (size f hf)
    simp only [ite_eq_right nd, ite_true, zero_add, inter_self, ← sq]
    exact (Nat.mul_le_mul_right (k Y f ^ 2) le).trans (by ring_nf; exact le_rfl)
  · rw [ite_eq_right e, add_zero]
    by_cases d : Disjoint f g
    · simp [d, disjoint_iff_inter_eq_empty.mp d]
    rw [ite_eq_right d, zero_add]
    have le := (card_le_card (inter_subset_right (s₁ := Y) (s₂ := f ∩ g))).trans (lin f hf g hg e)
    exact (Nat.mul_le_mul_right _ le).trans (by simp)

theorem weightedPairs {q : ℕ} (size : ∀ f ∈ E, f.card ≤ q+1)
    (lin : Petals.Linear E) :
    Y.card * B Y E + L Y E ^ 2 ≤ Y.card * (T Y E ^ 2 + q * L Y E) := by
  have cs := sum_mul_sq_le_sq_mul_sq Y (fun _ => (1 : ℕ)) (mass Y E)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, total] at cs
  have h := Nat.mul_le_mul_left Y.card (squareBound Y E size lin)
  rw [mul_add] at h
  exact (Nat.add_le_add (Nat.le_refl _) cs).trans h

#print axioms weightedPairs
end Uniform
