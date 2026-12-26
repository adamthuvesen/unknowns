import uniform.Definitions

namespace Uniform
set_option maxHeartbeats 1500000

private def slope (q : ℕ) : ℚ :=
  (4/9 * (if q = 4 then 53/50 else 1)) /
    ((q : ℚ)^3 * (2 - (1/(q : ℚ))^2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem small :
    ∀ a : Fin 4, ∀ b : Fin (2*(a.val+4)+1),
      2/3 ≤ ((a.val+4 : ℚ)+1)/(b.val+1 : ℚ) +
        slope (a.val+4) * G (a.val+4) (b.val+1) := by
  decide +kernel

private theorem middle {z u : ℚ} (lo : 2/5 ≤ z) (hi : z ≤ 3/5)
    (hu : 0 < u) (hs : u ≤ 1/8) :
    1/128 ≤ max 0 (((1-z)^2 - (2*z-1)*u + u^2) /
      (2*(1+u)*(2-z+u) / min z (1-z) + 1/(1-z))) := by
  have g : 2/5 ≤ min z (1-z) := le_min lo (by linarith)
  have gp : 0 < min z (1-z) := by linarith only [g]
  have zp : 0 < 1-z := by linarith
  have a : 3/20 ≤ (1-z)^2 - (2*z-1)*u + u^2 := by
    nlinarith [sq_nonneg (u-(2*z-1)/2)]
  have t : 2*(1+u)*(2-z+u) / min z (1-z) ≤ 21/2 := by
    apply (div_le_iff₀ gp).mpr
    nlinarith [mul_le_mul (show 1+u ≤ 9/8 by linarith)
      (show 2-z+u ≤ 69/40 by linarith) (by linarith) (by norm_num)]
  have t' : 1/(1-z) ≤ 5/2 := (div_le_iff₀ zp).mpr (by linarith)
  apply le_max_of_le_right
  have pos : 0 < 2-z+u := by linarith
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

private theorem analytic {u z ε : ℚ} (hu : 0 < u) (hs : u ≤ 1/8)
    (lo : 0 < 1+z) (hi : z < 1) (ep : 0 ≤ ε)
    (mid : 2/5 ≤ z → z ≤ 3/5 → 1/128 ≤ ε) :
    2/3 ≤ 1/(1+z) + (4/9)/(2-u^2) *
      ((2-u^2)*z - 1 + ε - u*(1+u)^2*(z-1/2)^2) := by
  have u2 : u^2 ≤ 1/64 := by nlinarith
  have dp : 0 < 2-u^2 := by linarith
  have mul : u*(1+u)^2 ≤ 81/512 := by
    have t : (1+u)^2 ≤ 81/64 := by nlinarith
    linarith only [mul_le_mul hs t (sq_nonneg _) (by norm_num)]
  have coef : 4/5 ≤ (2-u^2)/(1+z)-u*(1+u)^2 := by
    have low : 127/128 ≤ (2-u^2)/(1+z) := (le_div_iff₀ lo).mpr (by linarith)
    linarith
  have good : u^2/2 ≤ ε + (4/5)*(z-1/2)^2 := by
    by_cases close : 2/5 ≤ z ∧ z ≤ 3/5
    · nlinarith [mid close.1 close.2, sq_nonneg (z-1/2)]
    · rcases not_and_or.mp close with h | h <;> nlinarith
  have final := good.trans (add_le_add_right (mul_le_mul_of_nonneg_right coef
      (sq_nonneg (z-1/2))) ε)
  field_simp [lo,dp] at final ⊢
  linarith only [final]
private theorem bounds {q d : ℕ} (hq : 8 ≤ q) (hd : 1 ≤ d) (hd' : d ≤ 2*q+1) :
    2/3 ≤ ((q : ℚ)+1)/d + slope q * G q d := by
  let z := p q d
  let u := 1/(q : ℚ)
  have q8 : 8 ≤ (q : ℚ) := by exact_mod_cast hq
  have qp : 0 < (q : ℚ) := by linarith
  have dp : 0 < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have rp : 0 < (q : ℚ)+1 := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hs : u ≤ 1/8 := (div_le_iff₀ qp).mpr (by linarith)
  have rel : z * ((q:ℚ)+1) = (d:ℚ) - ((q:ℚ)+1) := div_mul_cancel₀ _ rp.ne'
  have lo : 0 < 1+z := pos_of_mul_pos_left (b := (q:ℚ)+1) (by linarith) rp.le
  have hi : z < 1 := by
    have d2 : (d:ℚ) ≤ 2*q+1 := by exact_mod_cast hd'
    apply lt_of_mul_lt_mul_right _ rp.le
    linarith
  have ep : 0 ≤ eps q d := by
    unfold eps
    dsimp only
    split
    · exact le_rfl
    · exact le_max_left _ _
  have mid : 2/5 ≤ z → z ≤ 3/5 → 1/128 ≤ eps q d := by
    intro low high
    have n : ¬ d < q+3 := by
      intro contra
      have d2 : (d : ℚ) < q+3 := by exact_mod_cast contra
      linarith [mul_le_mul_of_nonneg_right low rp.le]
    simpa only [eps, ite_eq_right n] using (middle low high hu hs)
  have first : 1/(1+z) = ((q:ℚ)+1)/d := (div_eq_div_iff lo.ne' dp.ne').mpr (by linarith)
  have hg : G q d = (q:ℚ)^3 *
      ((2-u^2)*z - 1 + eps q d - u*(1+u)^2*(z-1/2)^2) := by
    change z * ((q:ℚ)+1) = h q d at rel
    unfold G charge loss cost
    rw [← rel]
    change _ = _ * ((2-u^2)*p q d - 1 + eps q d - u*(1+u)^2*(p q d-1/2)^2)
    unfold u z
    field_simp
    ring
  have ne : q ≠ 4 := by omega
  have hy : 0 < 2-u^2 := by nlinarith
  have h1 := analytic hu hs lo hi ep mid
  rw [first] at h1
  apply h1.trans_eq
  rw [hg]
  unfold slope
  rw [ite_eq_right ne, mul_one]
  unfold u at *
  field_simp

theorem scalar {q : ℕ} (hq : 4 ≤ q) :
    ∃ c : ℚ, 0 ≤ c ∧ ∀ d : ℕ, 1 ≤ d → d ≤ 2*q+1 →
    2/3 ≤ ((q : ℚ)+1)/d + c * G q d := by
  refine ⟨slope q, ?_, ?_⟩
  · have q4 : 4 ≤ (q : ℚ) := by exact_mod_cast hq
    have qp : 0 < (q : ℚ) := by linarith
    have u1 : 1/(q:ℚ) ≤ 1/4 := (div_le_iff₀ qp).mpr (by linarith)
    have u0 : 0 < 1/(q:ℚ) := by positivity
    have den : 0 < 2-(1/(q:ℚ))^2 := by nlinarith
    unfold slope
    split <;> positivity
  intro d hd hd'
  by_cases large : 8 ≤ q
  · exact bounds large hd hd'
  have qa : q - 4 + 4 = q := by omega
  have da : d - 1 + 1 = d := by omega
  have z := small ⟨q-4,by omega⟩ ⟨d-1,by simp only; omega⟩
  dsimp only at z
  have qc : ((q-4 : ℕ) : ℚ) + 4 = q := by exact_mod_cast qa
  rw [← Nat.cast_add_one, qc, qa, da] at z
  exact z

#print axioms scalar
end Uniform
