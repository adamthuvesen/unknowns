import hexagon.Model

open Finset
open scoped Classical
noncomputable section
namespace Hexagon.Weighted

variable {V E : Type} {adj arrow : V → V → Prop} {X Y : E → V}

private theorem reverseWindow (gr : GraphLaws adj) {u x v : V}
    (p : Survives adj u x v) : Survives adj v x u := by
  refine ⟨p.right, p.left, p.distinct.symm, fun h => p.noTriangle (gr.sym h), ?_, ?_, ?_⟩
  · rintro ⟨ne,s,nd,len,valid⟩
    exact p.light ⟨ne.symm,s,nd,len,fun a ha => (valid a ha).symm⟩
  · rintro ⟨_,y,xy,yv,yu,light⟩
    exact p.noSquare ⟨p.light,y,xy,yu,yv,light⟩
  · rintro ⟨y,h,yv,yu,m⟩
    exact p.unmarked ⟨y,h,yu,yv,m.symm⟩

/-- View the two endpoint orders from u to v. The index remembers
    whether the middle edge is traversed forward or backward. -/
private def middle (X Y : E → V) : E ⊕ E → Inside V :=
  Sum.elim (fun e => ⟨X e, Y e⟩) (fun e => ⟨Y e, X e⟩)

private theorem middleInj (ed : Edges adj arrow X Y) : Function.Injective (middle X Y) := by
  have opp : ∀ e f, X e = Y f → Y e = X f → False := by
    intro e f a b
    have d := ed.dir e
    rw [a,b] at d
    exact ed.orient.2 _ _ (ed.dir f) d
  rintro (e|e) (f|f) eq
  · exact congrArg Sum.inl (ed.unique e f (congrArg Inside.first eq) (congrArg Inside.last eq))
  · exact False.elim (opp e f (congrArg Inside.first eq) (congrArg Inside.last eq))
  · exact False.elim (opp f e (congrArg Inside.first eq.symm) (congrArg Inside.last eq.symm))
  · exact congrArg Sum.inr (ed.unique e f (congrArg Inside.last eq) (congrArg Inside.first eq))

private theorem nonzeroLive {x y u v : V} (h : mass adj arrow x y u v ≠ 0) :
    live adj u x y v := by
  by_contra dead
  exact h (by simp [mass, flag, dead])

private theorem singletonBound (adj arrow : V → V → Prop) (x y u v : V) :
    mass adj arrow x y u v ≤ 2 := by
  unfold mass step flag
  split_ifs <;> norm_num

private theorem unitBound {x y u v : V} (no : ¬ arrow u x) :
    mass adj arrow x y u v ≤ 1 := by
  simp only [mass, step, flag, ite_eq_right no, add_zero, mul_one]
  split <;> norm_num

private theorem sumBound {I : Type} [Fintype I] (w : I → ℝ)
    (p : I → Inside V) (inj : Function.Injective p)
    (gr : GraphLaws adj) (respect : Respects adj arrow) (u v : V)
    (ok : ∀ i, w i ≠ 0 → Good adj u v (p i))
    (alone : ∀ i, w i ≤ 2)
    (paired : ∀ i, Outward arrow u v (p i) → w i ≤ 1) :
    ∑ i, w i ≤ 2 := by
  by_cases first : ∃ i, w i ≠ 0
  · obtain ⟨i,hi⟩ := first
    by_cases second : ∃ j, j ≠ i ∧ w j ≠ 0
    · obtain ⟨j,ji,hj⟩ := second
      have neq := inj.ne ji
      have gi := ok i hi
      have gj := ok j hj
      have only : ∑ k ∈ ({i,j} : Finset I), w k = ∑ k, w k := by
        apply sum_subset (subset_univ _)
        intro k _ h
        by_contra hk
        simp only [mem_insert, mem_singleton, not_or] at h
        have ki := inj.ne h.1
        have kj := inj.ne h.2
        have gk := ok k hk
        have size := (goodMultiplicity (u := u) (v := v) gr respect [p k, p j, p i]
          (by simp [ki,kj,neq]) (by simp [gi,gj,gk])).1
        simp at size
      rw [← only, sum_pair ji.symm]
      have out := (goodMultiplicity (u := u) (v := v) gr respect [p j,p i]
        (by simp [neq]) (by simp [gi,gj])).2
      have a := paired i (out _ (by simp) _ (by simp) neq.symm)
      have b := paired j (out _ (by simp) _ (by simp) neq)
      linarith
    · rw [sum_eq_single i]
      · exact alone i
      · exact fun j _ ne => Classical.byContradiction fun hj => second ⟨j,ne,hj⟩
      · simp
  · have zero : ∀ i, w i = 0 := fun i =>
      Classical.byContradiction fun h => first ⟨i,h⟩
    simp [zero]

/-- At fixed endpoints the two orders share a capacity of two. -/
theorem capacity {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {adj arrow : V → V → Prop} {X Y : E → V} (ed : Edges adj arrow X Y) (u v : V) :
    (∑ e, mass adj arrow (X e) (Y e) u v) +
    (∑ e, mass adj arrow (X e) (Y e) v u) ≤ 2 := by
  let w : E ⊕ E → ℝ := Sum.elim
    (fun e => mass adj arrow (X e) (Y e) u v)
    (fun e => mass adj arrow (X e) (Y e) v u)
  suffices h : ∑ i, w i ≤ 2 by
    rw [Fintype.sum_sum_type] at h
    exact h
  apply sumBound w (middle X Y) (middleInj ed) ed.graph ed.respect u v
  · rintro (e|e) h
    · have a := nonzeroLive (adj := adj) (arrow := arrow) (x := X e) (y := Y e)
        (u := u) (v := v) h
      exact goodOfSurvives ed.graph a.1 a.2
    · have a := nonzeroLive (adj := adj) (arrow := arrow) (x := X e) (y := Y e)
        (u := v) (v := u) h
      exact goodOfSurvives ed.graph (reverseWindow ed.graph a.2) (reverseWindow ed.graph a.1)
  · rintro (e|e)
    · exact singletonBound adj arrow (X e) (Y e) u v
    · exact singletonBound adj arrow (X e) (Y e) v u
  · rintro (e|e) out
    · have a := out.resolve_right (fun b => ed.orient.2 _ _ (ed.dir e) b.1)
      exact unitBound (adj := adj) (y := Y e) (v := v) (ed.orient.2 _ _ a.1)
    · have b := out.resolve_left (fun a => ed.orient.2 _ _ (ed.dir e) a.2)
      exact unitBound (adj := adj) (y := Y e) (v := u) (ed.orient.2 _ _ b.2)

#print axioms capacity

end Hexagon.Weighted
