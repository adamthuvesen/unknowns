import hexagon.Model

open Finset
open scoped Classical
noncomputable section
namespace Hexagon.Weighted

set_option maxHeartbeats 1500000
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable {adj arrow : V → V → Prop} {X Y : E → V}

omit [Fintype V] in
theorem arcFlag (ed : Edges adj arrow X Y) (v w : V) :
    arc X Y v w = flag (arrow v w) := by
  unfold arc fiber flag
  by_cases a : arrow v w
  · obtain ⟨e, rfl, rfl⟩ := (ed.covers _ _).mp a
    rw [Finset.sum_eq_single e]
    · simp [a]
    · intro b _ h
      by_cases k : X b = X e
      · simp [k, show Y b ≠ Y e from fun r => h (ed.unique b e k r)]
      · simp [k]
    · simp
  · simp only [a, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro e _
    by_cases h : X e = v
    · simp [h, show Y e ≠ w from fun r => a ((ed.covers _ _).mpr ⟨e,h,r⟩)]
    · simp [h]

omit [Fintype V] in
theorem arcFlip (X Y : E → V) (v w : V) : arc Y X v w = arc X Y w v := by
  unfold arc fiber
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases a : X e = w <;> by_cases b : Y e = v <;> simp [a,b]

omit [Fintype V] in
theorem localWeight (ed : Edges adj arrow X Y) (v w : V) :
    neighborhood X Y 1 v w = adjW adj v w ∧
    neighborhood X Y 2 v w = adjW adj v w * step arrow w v := by
  unfold neighborhood
  rw [arcFlip, arcFlag ed, arcFlag ed]
  unfold adjW step flag
  rcases em (arrow v w) with f|f
  · simp [f,ed.orient.2 v w f,(ed.orient.1 v w).mpr (.inl f)]
  · by_cases b : arrow w v
    · norm_num [b,f,(ed.orient.1 v w).mpr (.inr b)]
    · simp [f,b,ed.orient.1]

theorem neighbors (ed : Edges adj arrow X Y) (v : V) (h : V → ℝ) :
    (∑ w, adjW adj v w * h w) =
    fiber X (fun e => h (Y e)) v + fiber Y (fun e => h (X e)) v := by
  simp only [← (localWeight ed _ _).1, neighborhood, one_mul, add_mul, Finset.sum_add_distrib]
  rw [arc_sum, arc_sum, add_comm]

theorem deg_eq (ed : Edges adj arrow X Y) (v : V) :
    ∑ w, adjW adj v w = degree X Y v := by
  simpa only [degree,count,mul_one] using neighbors ed v (fun _ => 1)

def bad (adj : V → V → Prop) (x u v : V) : ℝ :=
  flag (adj x u ∧ adj x v ∧ ¬ Survives adj u x v)

theorem badLocal (ed : Edges adj arrow X Y) (x : V) :
    (∑ u, ∑ v, bad adj x u v) ≤ 20 * degree X Y x := by
  let P (p : V × V) := adj x p.1 ∧ adj x p.2 ∧ ¬ Survives adj p.1 x p.2
  let s := univ.filter (adj x)
  let t := univ.filter P
  let f (p : V × V) : Inside V := ⟨p.1,p.2⟩
  have inj : Function.Injective f := by
    rintro ⟨_,_⟩ ⟨_,_⟩ e
    simpa [f] using e
  have h := badCount ed.graph x s.toList (by simp [s]) (t.toList.map f)
    (t.nodup_toList.map inj) (by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      have hh := (mem_filter.mp (mem_toList.mp hp)).2
      exact ⟨⟨hh.1,hh.2.1⟩,hh.2.2⟩)
  rw [List.length_map, length_toList, length_toList] at h
  have A : (∑ u, ∑ v, bad adj x u v) = (t.card : ℝ) := by
    change (∑ u, ∑ v, flag (P (u,v))) = (t.card : ℝ)
    rw [← Fintype.sum_prod_type (fun p : V × V => flag (P p))]
    refine Eq.trans ?_ (Finset.sum_boole (R:=ℝ) P univ)
    exact Finset.sum_congr rfl fun p _ => by by_cases h : P p <;> simp [h, flag]
  have B : degree X Y x = (s.card : ℝ) := by
    rw [← deg_eq ed]
    exact Finset.sum_boole (adj x) univ
  rw [A,B]
  exact_mod_cast h

#print axioms badLocal
end Hexagon.Weighted
