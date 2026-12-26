import hexagon.Grid

namespace Hexagon.Grid

/-- All supporting lines of the positive-part cube. The shift undoes
the offset used to store the second coordinate as a natural number. -/
private def Supports (w q d : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → 3 * t^2 * (q - 2*w) - 2 * t^3 ≤ d * w^2

private theorem cellSupports (w : Nat) (p : Cell) (ok : p.good w = true) :
    Supports w (valQ p) (valD p) := by
  let z := p.q - 2*w
  have check : z*z*z ≤ p.d*w*w := of_decide_eq_true ok
  have cube : (z : ℝ)^3 ≤ (p.d : ℝ)*(w : ℝ)^2 := by
    rw [pow_succ, sq, sq, ← mul_assoc]
    exact_mod_cast check
  have shift : (p.q : ℝ) ≤ z + 2 * (w : ℝ) := by
    exact_mod_cast (show p.q ≤ z + 2*w by unfold z; omega)
  unfold Supports valQ valD
  intro t ht
  have hs : 0 ≤ (z : ℝ) - ((p.q : ℝ) - 2*w) := by linarith only [shift]
  linarith only [cube, mul_nonneg (sq_nonneg ((z : ℝ)-t)) (show 0 ≤ (z : ℝ)+2*t by positivity),
    mul_nonneg (sq_nonneg t) hs]

private theorem bezMono {f g : Idx → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, f i ≤ g i) : bez f x ≤ bez g x := by
  have hx0 := hx.1
  have h1 := sub_nonneg.mpr hx.2
  unfold bez cubic
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · exact mul_le_mul_of_nonneg_right (h .a) (by positivity)
      · gcongr
        exact h .b
    · gcongr
      exact h .c
  · exact mul_le_mul_of_nonneg_right (h .d) (by positivity)

private theorem bezAffine (f : Idx → ℝ) (x r s : ℝ) :
    bez (fun k => r * f k + s) x = r * bez f x + s := by
  unfold bez cubic
  ring

private theorem bezSupports {w : ℝ} {q d : Idx → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ k, Supports w (q k) (d k)) : Supports w (bez q x) (bez d x) := by
  intro t ht
  have m : bez (fun k => 3 * t^2 * q k + (-6 * t^2 * w - 2 * t^3)) x ≤
      bez (fun k => w^2 * d k + 0) x := by
    apply bezMono hx
    intro k
    linarith only [h k t ht]
  rw [bezAffine, bezAffine] at m
  linarith only [m]

private theorem supportsBound {w q d : ℝ} (h : Supports w q d) :
    (q - 2*w)^3 ≤ d * w^2 := by
  rcases le_total 0 (q - 2*w) with hp | hn
  · linarith only [h _ hp]
  · linarith only [h 0 le_rfl, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (q-2*w)) hn]

/-- Passing all 4⁶ control tests proves the bound on the entire box. -/
theorem leaf (p : Grid) (w : Nat) (_hw : 0 < w)
    (ok : ∀ X I O Y J Q, (p X I O Y J Q).good w = true)
    (x i o y j q : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hi : i ∈ Set.Icc (0:ℝ) 1)
    (ho : o ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hj : j ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (value p valQ x i o y j q - 2 * (w : ℝ)) ^ 3 ≤ value p valD x i o y j q * (w : ℝ)^2 := by
  apply supportsBound
  unfold value
  refine bezSupports hx fun X => bezSupports hi fun I => bezSupports ho fun O =>
    bezSupports hy fun Y => bezSupports hj fun J => bezSupports hq fun Q => ?_
  exact cellSupports w _ (ok X I O Y J Q)

#print axioms leaf
end Hexagon.Grid
