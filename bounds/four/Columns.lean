import four.Support
import four.Table

namespace Petals.Four
open Finset

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {x y : V} {i : Finset V}

private theorem sum_range (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    (dx : degree E x = 6 ∨ degree E x = 7) (y : V) :
    (degree E x - 4) * t E x y ≤ ∑ j ∈ arms E x, p E x y j ∧
    (∑ j ∈ arms E x, p E x y j) ≤ 3 * t E x y := by
  let K := (kept E x).filter (y ∈ ·)
  have size : K.card = t E x y := rfl
  have lo : (degree E x-3)*t E x y ≤ ∑ f ∈ K, (f ∩ neighbors E x).card := by
    rw [Nat.mul_comm,← size,← Nat.cast_id K.card,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro f hf
    exact Nat.sub_le_iff_le_add.mpr (mem_filter.mp (mem_filter.mp hf).1).2.2
  have up : (∑ f ∈ K, (f ∩ neighbors E x).card) ≤ t E x y*4 := by
    rw [← size,← Nat.cast_id K.card,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro f hf
    exact (card_le_card inter_subset_left).trans (uniform f (mem_filter.mp (mem_filter.mp hf).1).1).le
  have tot := sum_p lin x y
  unfold K at lo up
  rcases dx with h|h <;> rw [h] at lo tot ⊢ <;> omega

private def hiCap (T : ℕ) (small : Bool) : ℕ := if small then min T 3 else T

set_option maxHeartbeats 3000000 in
private theorem table :
    ∀ d : Fin 2, ∀ b : Fin 8, ∀ s : Fin 22, ∀ small : Bool,
    let D := d.val+6
    let T := b.val
    let S := s.val
    let lo := T-3
    let up := hiCap T small
    (D-4)*T ≤ S → S ≤ 3*T → (D-1)*lo ≤ S → S ≤ (D-1)*up →
    0 ≤ entry D T small ∧
    entry D T small + (↑((lo+up)*S) : ℤ) ≤
      (if D = 6 then 6*(S:ℤ)-3*T else 15*(T:ℤ)) + ↑((D-1)*(lo*up)) := by
  decide +kernel

private theorem numeric {D T S Q : ℕ} (small : Bool) (dx : D = 6 ∨ D = 7)
    (lo : (D-4)*T ≤ S) (hi : S ≤ 3*T)
    (bot : (D-1)*(T-3) ≤ S) (top : S ≤ (D-1)*hiCap T small)
    (sq : Q+(D-1)*((T-3)*hiCap T small) ≤ (T-3+hiCap T small)*S) :
    0 ≤ entry D T small ∧ entry D T small ≤
      (if D = 6 then 6*(S:ℤ)-3*T-Q else 15*(T:ℤ)-Q) := by
  have bound : T < 8 := by
    rcases dx with rfl|rfl <;> omega
  have eq : D-6+6 = D := by omega
  have data := table ⟨D-6,by omega⟩ ⟨T,bound⟩ ⟨S,by omega⟩ small
  dsimp only at data
  rw [eq] at data
  obtain ⟨a,b⟩ := data lo hi bot top
  exact ⟨a,by split at * <;> omega⟩

private theorem zero_on_arm (_hi : i ∈ arms E x) (hy : y ∈ i.erase x) :
    p E x y i = 0 := by
  unfold p degree
  rw [card_eq_zero]
  apply filter_eq_empty_iff.mpr
  intro f hf
  exact disjoint_left.mp (mem_filter.mp hf).2 (mem_of_mem_erase hy)

theorem cost_bound (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    (dx : degree E x = 6 ∨ degree E x = 7) (hi : i ∈ arms E x) (hy : y ∈ i.erase x)
    (small : Bool) (bound : small = true → ∀ j ∈ arms E x, j ≠ i → p E x y j ≤ 3) :
    0 ≤ entry (degree E x) (t E x y) small ∧
    entry (degree E x) (t E x y) small ≤ cost E x y := by
  let A := (arms E x).erase i
  let T := t E x y
  let L := T-3
  let U := hiCap T small
  let f := p E x y
  have car : A.card = degree E x - 1 := card_erase_of_mem hi
  have range (j : Finset V) (hj : j ∈ A) : L ≤ f j ∧ f j ≤ U := by
    obtain ⟨ji,hj⟩ := mem_erase.mp hj
    have out : y ∉ j.erase x := disjoint_left.mp (arm_pair lin x hi hj ji.symm) hy
    obtain ⟨a,b⟩ := arm_hits uniform lin hj out
    refine ⟨Nat.sub_le_iff_le_add.mpr b,?_⟩
    unfold U hiCap
    split
    · rename_i h
      exact le_min a (bound h j hj ji)
    · exact a
  have bot : A.card*L ≤ ∑ j ∈ A, f j := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      sum_le_sum (s := A) (fun j hj => (range j hj).1)
  have top : (∑ j ∈ A, f j) ≤ A.card*U := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using
      sum_le_card_nsmul A f U fun j hj => (range j hj).2
  have chord (j : Finset V) (hj : j ∈ A) :
      f j^2 + L*U ≤ (L+U)*f j := by
    obtain ⟨a,b⟩ := range j hj
    nlinarith
  have sq := sum_le_sum chord
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at sq
  have z : f i = 0 := zero_on_arm hi hy
  have s : (∑ j ∈ arms E x, f j) = ∑ j ∈ A, f j := by
    rw [← add_sum_erase _ _ hi,z,zero_add]
  have q : (∑ j ∈ arms E x, (f j)^2) = ∑ j ∈ A, (f j)^2 := by
    rw [← add_sum_erase _ _ hi,z]; simp [A]
  obtain ⟨lo,up⟩ := sum_range uniform lin dx y
  rw [s] at lo up
  rw [car] at sq bot top
  obtain ⟨nn,le⟩ := numeric small dx lo up bot top sq
  rw [← s,← q] at le
  push_cast at le
  refine ⟨nn,?_⟩
  unfold cost
  exact le
end Petals.Four
