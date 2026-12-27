import five.Columns
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import five.Local

namespace Petals.Five
open Finset Four

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {e : Finset V}

private theorem entry_nonneg {D t : ℕ} (active : Active D) (h : t < 9) :
    0 ≤ entry D t false := by
  have table : ∀ d : Fin 3, ∀ t : Fin 9, 0 ≤ entry (d.val+7) t.val false := by decide
  have := table ⟨D-7, by unfold Active at active; omega⟩ ⟨t, h⟩
  rwa [Nat.sub_add_cancel (by unfold Active at active; omega)] at this

private theorem low_le {D : ℕ} (active : Active D) (t : ℕ) : low D ≤ entry D t false := by
  by_cases h : t < 9
  · refine le_trans ?_ (entry_nonneg active h)
    unfold low; split <;> decide
  · unfold entry
    rcases active with rfl | rfl | rfl <;> simp [List.getD, not_lt.mp h]

theorem lower (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E)
    {x y z : V} (he : e ∈ E) (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e)
    (yx : y ≠ x) (zx : z ≠ x) (yz : y ≠ z) (active : Active (degree E x)) :
    floorCost (degree E x) (degree E y) (degree E z) ≤ cost E x y := by
  have hi : e ∈ arms E x := mem_filter.mpr ⟨he, hx⟩
  have hy : y ∈ e.erase x := mem_erase.mpr ⟨yx, hy⟩
  have hz : z ∈ e.erase x := mem_erase.mpr ⟨zx, hz⟩
  have base := cost_bound uniform lin active hi hy false (by simp)
  have top := t_le hi hy
  unfold floorCost
  split
  · exact (low_le active _).trans base
  split
  · rename_i high
    have := cost_bound uniform lin active hi hy true
      (fun _ _ => capped uniform lin free hi hy hz yz high)
    rwa [retained_degree uniform lin free hi hy hz yz high] at this
  split
  · rename_i h
    have drop := few_dropped uniform lin free active hi hy hz yz h.1 h.2
    split
    · rename_i nine
      rw [ite_eq_left nine] at drop
      rwa [show t E x y = degree E y - 1 by omega] at base
    · rename_i other
      rw [ite_eq_right other] at drop
      rcases (show t E x y = degree E y - 1 ∨ t E x y = degree E y - 2 ∨
        t E x y = degree E y - 3 by omega) with h | h | h <;> rw [h] at base
      · exact (min_le_left _ _).trans base
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans base
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans base
  · exact (entry_nonneg active (by omega)).trans base

private theorem floor_cap (D d r : ℕ) : floorCost D (cap d) (cap r) = floorCost D d r := by
  by_cases h : 10 ≤ d
  · have : 10 ≤ cap d := by unfold cap; omega
    rw [floorCost, ite_eq_left this, floorCost, ite_eq_left h]
  · have hd : cap d = d := by unfold cap; omega
    have six : 6 ≤ cap r ↔ 6 ≤ r := by unfold cap; omega
    have five : cap r = 5 ↔ r = 5 := by unfold cap; omega
    simp only [floorCost, hd, six, five]

private theorem net_cap (D : ℕ) (f : ℕ → ℤ) : net (cap D) (f (cap D)) = net D (f D) := by
  by_cases h : 10 ≤ D
  · have hc : cap D = 10 := by unfold cap; omega
    have a : ¬ Active D := by unfold Active; omega
    simp [hc, net, pay, a, not_lt.mpr h, show ¬ Active 10 by decide]
  · rw [show cap D = D by unfold cap; omega]

/-- List the points of a five-element set in decreasing order of degree. -/
private theorem sorted {s : Finset V} (h : s.card = 5) (d : V → ℕ) :
    ∃ v : Fin 5 → V, Function.Injective v ∧ univ.image v = s ∧
      ∀ i j, i ≤ j → d (v j) ≤ d (v i) := by
  let list := (s.equivFinOfCardEq h).symm
  let key (i : Fin 5) := OrderDual.toDual (d (list i))
  let v (i : Fin 5) : V := list (Tuple.sort key i)
  have inj : Function.Injective v :=
    Subtype.val_injective.comp (list.injective.comp (Tuple.sort key).injective)
  refine ⟨v, inj, eq_of_subset_of_card_le ?_ ?_, fun i j le => Tuple.monotone_sort key le⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (list _).2
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, h]

/-- Every edge receives weight at least 8000. -/
theorem edge_bound (uniform : ∀ h ∈ E, h.card = 5) (lin : Linear E) (free : CrownFree E)
    (he : e ∈ E) : (8000 : ℤ) ≤ ∑ x ∈ e, (pay (degree E x) + transfer E x e) := by
  obtain ⟨v, inj, img, order⟩ := sorted (uniform e he) (degree E)
  have mem (i : Fin 5) : v i ∈ e := img ▸ mem_image_of_mem v (mem_univ i)
  have pos (i : Fin 5) : 0 < degree E (v i) := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, mem i⟩⟩
  let index (i : Fin 5) : Fin 10 := ⟨cap (degree E (v i)) - 1, by unfold cap; omega⟩
  have value (i : Fin 5) : (index i).val + 1 = cap (degree E (v i)) := by
    have := pos i
    simp only [index, cap]; omega
  have down (i j : Fin 5) (h : i ≤ j) : index j ≤ index i := by
    have := order i j h
    simp only [index, cap, Fin.mk_le_mk]; omega
  have table := checkNet (index 0) (index 1) (down 0 1 (by decide))
    (index 2) (down 1 2 (by decide)) (index 3) (down 2 3 (by decide))
    (index 4) (down 3 4 (by decide)) (by
      intro two top
      have leafless : ∀ z ∈ e, 2 ≤ degree E z := by
        intro z hz
        rw [← img] at hz
        obtain ⟨i, _, rfl⟩ := mem_image.mp hz
        have := order i 4 (by omega)
        have := value 4
        unfold cap at this
        omega
      have high : 2*5 ≤ degree E (v 0) := by
        have := value 0
        unfold cap at this
        omega
      have := low_neighbors (by decide) uniform lin free he leafless (mem 0) high (mem 1)
        (inj.ne (by decide))
      have := value 1
      unfold cap at this
      omega)
  simp only [value, totalNet, floor_cap] at table
  have corner (i j k l m : Fin 5) (j' k' l' m' : Fin 5)
      (list : ({i,j,k,l,m} : Finset (Fin 5)) = univ)
      (nodup : [i,j,k,l,m].Nodup)
      (nj : j' ≠ i ∧ j' ≠ j) (nk : k' ≠ i ∧ k' ≠ k) (nl : l' ≠ i ∧ l' ≠ l) (nm : m' ≠ i ∧ m' ≠ m) :
      net (degree E (v i)) (floorCost (degree E (v i)) (degree E (v j)) (degree E (v j')) +
        floorCost (degree E (v i)) (degree E (v k)) (degree E (v k')) +
        floorCost (degree E (v i)) (degree E (v l)) (degree E (v l')) +
        floorCost (degree E (v i)) (degree E (v m)) (degree E (v m'))) ≤
      pay (degree E (v i)) + transfer E (v i) e := by
    unfold net transfer
    split
    · next active =>
      have bound (a b : Fin 5) (ai : a ≠ i) (b' : b ≠ i ∧ b ≠ a) :=
        lower uniform lin free he (mem i) (mem a) (mem b) (inj.ne ai) (inj.ne b'.1)
          (inj.ne b'.2.symm) active
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true] at nodup
      obtain ⟨⟨ij, ik, il, im⟩, ⟨jk, jl, jm⟩, ⟨kl, km⟩, lm⟩ := nodup
      have points : e.erase (v i) = {v j, v k, v l, v m} := by
        rw [← img, ← list]
        simp only [image_insert, image_singleton]
        rw [erase_insert]
        simp [inj.eq_iff, ij, ik, il, im]
      rw [points, sum_insert (by simp [inj.eq_iff, jk, jl, jm]),
        sum_insert (by simp [inj.eq_iff, kl, km]), sum_insert (by simp [inj.eq_iff, lm]),
        sum_singleton]
      have pos : 0 ≤ factor (degree E (v i)) := by unfold factor; split <;> [decide; split] <;> decide
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ pos
      apply sub_le_sub_right
      linarith only [bound j j' (Ne.symm ij) nj, bound k k' (Ne.symm ik) nk,
        bound l l' (Ne.symm il) nl, bound m m' (Ne.symm im) nm]
    · exact le_rfl
  have uncap (D a b c d a' b' c' d' : ℕ) := net_cap D fun D =>
    floorCost D a a' + floorCost D b b' + floorCost D c c' + floorCost D d d'
  simp only [uncap] at table
  have c0 := corner 0 1 2 3 4 2 1 1 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have c1 := corner 1 0 2 3 4 2 0 0 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have c2 := corner 2 0 1 3 4 1 0 0 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have c3 := corner 3 0 1 2 4 1 0 0 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have c4 := corner 4 0 1 2 3 1 0 0 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have total : ∑ x ∈ e, (pay (degree E x) + transfer E x e) =
      ∑ i, (pay (degree E (v i)) + transfer E (v i) e) := by
    rw [← sum_image (f := fun x => pay (degree E x) + transfer E x e) (inj.injOn), img]
  rw [total, show (univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  linarith only [table, c0, c1, c2, c3, c4]

end Petals.Five
