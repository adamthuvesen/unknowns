import crown.CrownLimit

namespace Petals
open Finset
variable {V : Type*} [DecidableEq V] {U : Finset V} {D : Finset (Finset V)}
    {O : Finset V → Finset V} {H : Finset V}

set_option maxHeartbeats 3000000

def threshold (t : ℕ) := t^14 * 2^((1+4*t^45)*(1+2*t^3))

theorem reduced_bound {t a : ℕ} (ht : 2000 ≤ t) (ha : 3 ≤ a)
    (scale : threshold t ≤ a) (sys : Erasure D O H)
    (bounds : ∀ e ∈ D, e ⊆ U ∧ a-1 ≤ e.card ∧ e.card ≤ a)
    (deg : ∀ x, degree D x ≤ 2*a) :
    (D.card : ℝ) ≤ (1+2000/(t:ℝ))*U.card := by
  let K := 1+4*t^45
  let B := 1+2*t^3
  let L : ℝ := 2^(K*B)
  let r : ℝ := a
  let ε : ℝ := 1/t
  have ht' : (2000 : ℝ) ≤ t := by exact_mod_cast ht
  have hr' : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ a by omega)
  have hl : 1 ≤ L := one_le_pow₀ (by norm_num)
  have scale' : (t:ℝ)^14 * L ≤ r := by
    unfold r L K B
    unfold threshold at scale
    exact_mod_cast scale
  have base : (t:ℝ)^14 ≤ r :=
    (le_mul_of_one_le_right (by positivity) hl).trans scale'
  obtain ⟨he,small,hr,room,big,par,nn,kk,bb⟩ := scale_parameters ht' base
  have enough : 1+4/(ε^17*ε^28) ≤ (K:ℝ) := by
    unfold K
    push_cast
    exact kk
  have cover : 2 < (B:ℝ)*ε^3 := by
    unfold B
    push_cast
    exact bb
  have inside : ∀ e ∈ D, e ⊆ U := fun e h => (bounds e h).1
  have width : ∀ e ∈ D, (e.card:ℝ) ≤ r := fun e h => Nat.cast_le.mpr (bounds e h).2.2
  have low : ∀ e ∈ D, r-1 ≤ (e.card : ℝ) := by
    intro e h
    have le : a ≤ e.card + 1 := by have := (bounds e h).2.1; omega
    rw [sub_le_iff_le_add]
    unfold r
    exact_mod_cast le
  have cap : ∀ x, (degree D x : ℝ) ≤ 2*r := by
    intro x
    unfold r
    exact_mod_cast deg x
  obtain ⟨C,R,part⟩ := sys.clusters hr he small room width (fun _ _ x _ => cap x)
  have pos : 0 < ε := he
  obtain ⟨b,exc,upper⟩ := upper_partition (U := U) (τ := ε^3) (c := ε^2/2)
    (δ := ε^17) (η := ε^28) sys hr (by positivity) (by positivity) (by positivity) big
    (by positivity) enough cover width cap part par nn rfl
  have count := part.count_le
  rw [← mul_assoc] at count
  exact combine_bounds ht' hl scale' (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    count (part.residual_le hr' he.le sys.reduced_linear inside low width)
    exc (part.energy_lower sys.reduced_linear inside) upper

variable [Fintype V]

/-- Adak–Verma, Conjecture 9, with an arbitrarily small multiplicative excess
over one, uniformly in the vertex count at sufficiently large uniformity. -/
theorem crown_bound {t r : ℕ} {E : Finset (Finset V)}
    (ht : 2000 ≤ t) (hr : 3 ≤ r) (scale : threshold t ≤ r)
    (uniform : ∀ e ∈ E, e.card = r) (lin : Linear E) (free : CrownFree E) :
    (E.card : ℝ) ≤ (1+2000/(t:ℝ))*((Fintype.card V - highCount E r : ℕ) : ℝ) := by
  obtain ⟨U,D,O,H,sys,width,cap,sub,paid⟩ := erase_start hr uniform lin free
  have bound := reduced_bound ht hr scale sys width cap
  have cost : (U.card : ℝ) + ((E.card : ℝ) - D.card) ≤
      ((Fintype.card V - highCount E r : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_sub sub] using (Nat.cast_le (α := ℝ)).mpr paid
  have diff : (0 : ℝ) ≤ (E.card : ℝ) - D.card := sub_nonneg.mpr (Nat.cast_le.mpr sub)
  linarith only [bound, mul_le_mul_of_nonneg_left cost
    (show (0:ℝ) ≤ 1+2000/(t:ℝ) by positivity),
    mul_nonneg (show (0:ℝ) ≤ 2000/(t:ℝ) by positivity) diff]
end Petals
