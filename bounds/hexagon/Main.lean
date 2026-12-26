import hexagon.Capacity
import hexagon.Loss

open Finset
open scoped Classical
noncomputable section
namespace Hexagon.Weighted

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable {adj arrow : V → V → Prop} {X Y : E → V}

/-- One numerical hypothesis, independently verified on the six-dimensional cube. -/
def Certificate : Prop := ∀ U W : Kind, Q U W ^ 3 ≤ D U W

omit [Fintype V] in
theorem retained (ed : Edges adj arrow X Y) (e : E) (u v : V) :
    0 ≤ mass adj arrow (X e) (Y e) u v ∧
    mass adj arrow (X e) (Y e) u v ≤ allMass X Y e u v := by
  unfold allMass mass
  rw [(localWeight ed _ _).2, (localWeight ed _ _).1]
  by_cases h : live adj u (X e) (Y e) v
  · have a := h.1.left
    have b := h.2.right
    unfold adjW step flag
    simp [h,a,b]
    split <;> norm_num
  · unfold adjW step flag
    simp only [h, ↓reduceIte, zero_mul, le_refl, true_and]
    split_ifs <;> norm_num

theorem orientedBound (ed : Edges adj arrow X Y) (cert : Certificate)
    {r : ℝ} (hr : 0 < r) (hrn : r^3 = (Fintype.card V : ℝ)) :
    (Fintype.card E : ℝ) ≤ 0.598822 * Fintype.card V * r + 4800 * Fintype.card V := by
  obtain ⟨F,hF⟩ := realizes_exists X Y
  have b := finite_bound X Y F hF cert (fun e => mass adj arrow (X e) (Y e))
    (retained ed) (capacity ed) rfl hr hrn (totalLoss ed)
  linarith

theorem doubleCount (ed : Edges adj arrow X Y) :
    (∑ x, ∑ y, adjW adj x y) = 2 * (Fintype.card E : ℝ) := by
  have h (Z : E → V) : (∑ x, count Z x) = (Fintype.card E : ℝ) := by
    simpa using (incidence Z (fun _ => 1)).symm
  simp only [deg_eq ed, degree, Finset.sum_add_distrib, h, two_mul]

omit [DecidableEq V] in
/-- For simple graphs without a six-cycle, half the sum of the adjacency
matrix is at most 0.598822 n^(4/3) + 4800 n. Write r for the cube root of n. -/
theorem hexagonBound (cert : Certificate) (gr : GraphLaws adj)
    {r : ℝ} (hr : 0 < r) (hrn : r^3 = (Fintype.card V : ℝ)) :
    (∑ x, ∑ y, adjW adj x y) / 2 ≤
      0.598822 * Fintype.card V * r + 4800 * Fintype.card V := by
  obtain ⟨dir,ori,res⟩ := orientationExists gr
  let I := {p : V × V // dir p.1 p.2}
  let l : I → V := fun p => p.val.1
  let t : I → V := fun p => p.val.2
  have ed : Edges adj dir l t := by
    refine ⟨gr,ori,res,?_,?_⟩
    · intro e f a b
      exact Subtype.ext (Prod.ext a b)
    · intro x y
      exact ⟨fun h => ⟨⟨(x,y),h⟩,rfl,rfl⟩, by rintro ⟨e,rfl,rfl⟩; exact e.property⟩
  rw [doubleCount ed]
  linarith only [orientedBound ed cert hr hrn]

#print axioms hexagonBound
end Hexagon.Weighted
