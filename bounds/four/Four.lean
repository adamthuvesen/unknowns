import four.Columns
import four.Upper
import four.Local
import four.Edge

namespace Petals.Four
open Finset

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {e : Finset V}

theorem lower (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E) (free : CrownFree E)
    (he : e ∈ E) (x y z w : V) (eq : e = {x,y,z,w})
    (dx : degree E x = 6 ∨ degree E x = 7) :
    floorCost (degree E x) (degree E y) (degree E z) (degree E w) ≤ cost E x y := by
  have card := uniform e he
  rw [eq] at card
  have nx : x ∉ ({y,z,w} : Finset V) := by
    intro h
    rw [insert_eq_of_mem h] at card
    have := card_insert_le y ({z,w} : Finset V)
    have := card_le_two (a := z) (b := w)
    omega
  rw [card_insert_of_notMem nx] at card
  have ny : y ∉ ({z,w} : Finset V) := by
    intro h
    rw [insert_eq_of_mem h] at card
    have := card_le_two (a := z) (b := w)
    omega
  rw [card_insert_of_notMem ny] at card
  have zw : z ≠ w := by
    intro h
    rw [h] at card
    simp at card
  have hi : e ∈ arms E x := mem_filter.mpr ⟨he,by simp [eq]⟩
  have hy : y ∈ e.erase x := by rw [eq,erase_insert nx]; simp
  have hz : z ∈ e.erase x := by rw [eq,erase_insert nx]; simp
  have hw : w ∈ e.erase x := by rw [eq,erase_insert nx]; simp
  simp only [mem_insert,mem_singleton,not_or] at ny
  obtain ⟨yz,yw⟩ := ny
  change y ≠ z at yz
  change y ≠ w at yw
  have base := cost_bound uniform lin dx hi hy false (by simp)
  have nonneg := base.1.trans base.2
  have atZ := retained_degree uniform lin free dx hi hy hz yz
  have atW := retained_degree uniform lin free dx hi hy hw yw
  unfold floorCost
  split
  · exact nonneg
  split
  · rename_i high
    have upper3 : ∀ j ∈ arms E x, j ≠ e → p E x y j ≤ 3 := by
      rcases high with h|h|h
      · exact fun _ => capped uniform lin free dx hi hy hz yz h.2 ⟨y,hy,yz,h.1⟩
      · exact fun _ => capped uniform lin free dx hi hy hw yw h.2 ⟨y,hy,yw,h.1⟩
      · exact fun _ => capped uniform lin free dx hi hy hz yz h.1 ⟨w,hw,zw.symm,h.2⟩
    have r := (cost_bound uniform lin dx hi hy true (fun _ => upper3)).2
    rw [show t E x y = degree E y - 1 from
      high.elim (fun h => atZ h.2) (fun u => u.elim (fun h => atW h.2) (fun h => atZ h.1))] at r
    exact r
  split
  · rename_i dy
    split
    · rename_i four
      have drop := four.elim (few_dropped uniform lin free dx hi hy hz yz dy)
        (few_dropped uniform lin free dx hi hy hw yw dy)
      have cap : t E x y ≤ degree E y - 1 := by
        have sub : arms (kept E x) y ⊆ (arms E y).erase e := by
          intro h hh
          obtain ⟨kh,yh⟩ := mem_filter.mp hh
          obtain ⟨hE,xh,_⟩ := mem_filter.mp kh
          exact mem_erase.mpr ⟨fun h => xh (h.symm ▸ (mem_filter.mp hi).2),
            mem_filter.mpr ⟨hE,yh⟩⟩
        have b := card_le_card sub
        rw [card_erase_of_mem (show e ∈ arms E y from
          mem_filter.mpr ⟨he,mem_of_mem_erase hy⟩)] at b
        exact b
      have r := base.2
      rcases (show t E x y = degree E y - 1 ∨
          t E x y = degree E y - 1 - (7-degree E x) by omega) with h|h
      · rw [h] at r
        exact (min_le_left _ _).trans r
      · rw [h] at r
        exact (min_le_right _ _).trans r
    · exact nonneg
  split
  · rename_i high
    have r := base.2
    rw [high.elim atZ atW] at r
    exact r
  exact nonneg

/-- Adak and Verma, Conjecture 9, for all linear 4-uniform hypergraphs. -/
theorem four_crown [Fintype V] (uniform : ∀ h ∈ E, h.card = 4) (lin : Linear E)
    (free : CrownFree E) :
    3*E.card ≤ 4*(Fintype.card V - highCount E 4) :=
  (finish uniform lin free (fun _ dx => upper uniform lin free dx)
    (fun _ he => lower uniform lin free he)).1
end Petals.Four

#print axioms Petals.Four.four_crown
