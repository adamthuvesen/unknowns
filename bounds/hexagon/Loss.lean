import hexagon.Link

open Finset
open scoped Classical
noncomputable section
namespace Hexagon.Weighted

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {adj arrow : V → V → Prop} {X Y : E → V}

/-- Count directed edges against a function of both ends, either way round. -/
private theorem arcPairs (U W : E → V) (f : V → V → ℝ) :
    (∑ e, f (U e) (W e)) = ∑ x, ∑ y, arc U W x y * f x y := by
  simp only [arc_sum U W _ (f _), fiber]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp

private theorem charge (U W : E → V) (D : V → ℝ) (f : V → V → ℝ)
    (simple : ∀ x y, arc U W x y ≤ 1) (nonneg : ∀ x y, 0 ≤ f x y)
    (hD : ∀ x, 0 ≤ D x) (localBound : ∀ x, (∑ y, f x y) ≤ 20 * D x) :
    (∑ e, f (U e) (W e) / D (U e)) ≤ 20 * (Fintype.card V : ℝ) := by
  rw [arcPairs U W (fun x y => f x y / D x)]
  calc
    _ ≤ ∑ _x : V, (20 : ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        _ ≤ ∑ y, f x y / D x := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact mul_le_of_le_one_left (div_nonneg (nonneg x y) (hD x)) (simple x y)
        _ ≤ 20 := by
          rw [← Finset.sum_div]
          rcases (hD x).eq_or_lt with h | h
          · rw [← h]; norm_num
          · exact (div_le_iff₀ h).mpr (localBound x)
    _ = _ := by simp [mul_comm]

private theorem twoDegrees (e : E)
    (a b : V → ℝ) (da : ∑ u, adjW adj (X e) u = degree X Y (X e))
    (db : ∑ v, adjW adj (Y e) v = degree X Y (Y e)) :
    (∑ u, ∑ v, 2 * (a u * adjW adj (Y e) v + adjW adj (X e) u * b v)) /
        choices X Y e =
      2 * ((∑ u, a u) / degree X Y (X e) + (∑ v, b v) / degree X Y (Y e)) := by
  have hx : 0 < degree X Y (X e) := by
    unfold degree
    linarith only [count_endpoint X e, count_nonneg Y (X e)]
  have hy : 0 < degree X Y (Y e) := by
    unfold degree
    linarith only [count_endpoint Y e, count_nonneg X (Y e)]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, da, db, choices]
  field_simp

private theorem nonnegativeFlag (p : Prop) : 0 ≤ flag p := by
  unfold flag
  split <;> norm_num

omit [Fintype V] in
private theorem discard (ed : Edges adj arrow X Y) (e : E) (u v : V) :
    allMass X Y e u v - mass adj arrow (X e) (Y e) u v ≤
    2 * (bad adj (X e) u (Y e) * adjW adj (Y e) v +
      adjW adj (X e) u * bad adj (Y e) (X e) v) := by
  unfold allMass
  rw [(localWeight ed _ _).2, (localWeight ed _ _).1]
  have hs : step arrow u (X e) ≤ 2 := by unfold step flag; split <;> norm_num
  have hm : 0 ≤ mass adj arrow (X e) (Y e) u v :=
    mul_nonneg (nonnegativeFlag _) (add_nonneg zero_le_one (nonnegativeFlag _))
  have hb : 0 ≤ 2 * (bad adj (X e) u (Y e) * adjW adj (Y e) v +
      adjW adj (X e) u * bad adj (Y e) (X e) v) :=
    mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (nonnegativeFlag _) (nonnegativeFlag _))
      (mul_nonneg (nonnegativeFlag _) (nonnegativeFlag _)))
  by_cases hu : adj (X e) u
  · by_cases hv : adj (Y e) v
    · have he := ed.edge e
      have he' := ed.graph.sym he
      by_cases hp : Survives adj u (X e) (Y e) <;>
        by_cases hq : Survives adj (X e) (Y e) v <;>
        simp only [bad, live, mass, adjW, flag, hu, hv, he, he', hp, hq,
          not_true_eq_false, not_false_eq_true, and_true, true_and, false_and,
          ite_true, ite_false, one_mul, mul_one, zero_mul] <;> linarith only [hs]
    · have h0 : adjW adj (Y e) v = 0 := by simp [adjW,flag,hv]
      apply le_trans _ hb
      rw [h0,mul_zero]
      linarith only [hm]
  · have h0 : adjW adj (X e) u = 0 := by simp [adjW,flag,hu]
    apply le_trans _ hb
    rw [h0,zero_mul,zero_mul]
    linarith only [hm]

private theorem edgeLoss (ed : Edges adj arrow X Y) (e : E) :
    lost X Y (fun a => mass adj arrow (X a) (Y a)) e ≤
    2 * ((∑ u, bad adj (X e) u (Y e)) / degree X Y (X e) +
      (∑ v, bad adj (Y e) (X e) v) / degree X Y (Y e)) := by
  unfold lost
  rw [← twoDegrees e (fun u => bad adj (X e) u (Y e)) (bad adj (Y e) (X e))
    (deg_eq ed _) (deg_eq ed _)]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => discard ed e u v)
    (choices_pos X Y e).le

/-- Each failed two-step subwalk is charged to its own centre. The
other degree cancels before the sum over edges. -/
theorem totalLoss (ed : Edges adj arrow X Y) :
    (∑ e, lost X Y (fun a => mass adj arrow (X a) (Y a)) e) ≤
      80 * (Fintype.card V : ℝ) := by
  have simple (x y : V) : arc X Y x y ≤ 1 := by
    rw [arcFlag ed]
    unfold flag
    split <;> norm_num
  have rev (x y : V) : arc Y X x y ≤ 1 := by
    rw [arcFlip]
    exact simple y x
  have hn (v : V) : 0 ≤ degree X Y v := add_nonneg (count_nonneg _ _) (count_nonneg _ _)
  have tail := charge X Y (degree X Y) (fun x y => ∑ u, bad adj x u y) simple
    (fun _ _ => Finset.sum_nonneg fun _ _ => nonnegativeFlag _) hn
    (fun x => Finset.sum_comm.trans_le (badLocal ed x))
  have head := charge Y X (degree X Y) (fun y x => ∑ v, bad adj y x v) rev
    (fun _ _ => Finset.sum_nonneg fun _ _ => nonnegativeFlag _) hn (badLocal ed)
  have both := Finset.sum_le_sum (s:=Finset.univ) fun e _ => edgeLoss ed e
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at both
  linarith only [tail,head,both]

#print axioms totalLoss
end Hexagon.Weighted
