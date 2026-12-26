import uniform.Definitions

namespace Uniform
set_option maxHeartbeats 1400000

private theorem rangeP {q d : ℕ} (hq : 4 ≤ q) (big : q+3 ≤ d) (low : d ≤ 2*q+1) :
    0 < 1 / (q:ℚ) ∧ 1 / (q:ℚ) ≤ p q d ∧ p q d < 1 := by
  have Q : 4 ≤ (q:ℚ) := by exact_mod_cast hq
  have qp : 0 < (q:ℚ) := by linarith
  have dl : (q:ℚ)+3 ≤ d := by exact_mod_cast big
  have dh : (d:ℚ) ≤ 2*q+1 := by exact_mod_cast low
  unfold p h
  refine ⟨by positivity, (div_le_div_iff₀ qp (by positivity)).mpr ?_,
    (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  nlinarith

private theorem denom_pos {z u : ℚ} (u0 : 0 < u) (uz : u ≤ z) (z1 : z < 1) :
    0 < 2*(1+u)*(2-z+u)/min z (1-z) + 1/(1-z) := by
  have t : 0 < 2-z+u := by linarith
  have w : 0 < 1-z := by linarith
  have g : 0 < min z (1-z) := lt_min (by linarith) w
  positivity

theorem eps_le {q d : ℕ} (hq : 4 ≤ q) (big : q+3 ≤ d) (low : d ≤ 2*q+1) :
    eps q d ≤ 1 - p q d := by
  let z := p q d
  let u := 1/(q:ℚ)
  obtain ⟨u0,uz,z1⟩ : 0 < u ∧ u ≤ z ∧ z < 1 := rangeP hq big low
  have t : 0 < 2-z+u := by linarith
  have w : 0 < 1-z := by linarith
  have g : 0 < min z (1-z) := lt_min (by linarith) w
  simp only [eps,ite_eq_right (not_lt.mpr big)]
  refine max_le w.le ((div_le_iff₀ (denom_pos u0 uz z1)).mpr ?_)
  have upper : (1-z)^2 - (2*z-1)*u + u^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ z-u by linarith) (show 0 ≤ 2-(z-u) by linarith)]
  apply upper.trans
  rw [mul_add, mul_one_div_cancel w.ne']
  have : 0 ≤ (1-z)*(2*(1+u)*(2-z+u)/min z (1-z)) := by positivity
  exact le_add_of_nonneg_left this

private theorem finishLoss {z u δ : ℚ} (u0 : 0 < u) (uz : u ≤ z) (z1 : z < 1)
    (dl : 0 ≤ δ)
    (hm : 1-δ/(1-z) ≤ (2-z+u)*(z-u+2*(1+u)*δ/min z (1-z))+u) :
    max 0 (((1-z)^2 - (2*z-1)*u + u^2) /
      (2*(1+u)*(2-z+u) / min z (1-z) + 1/(1-z))) ≤ δ := by
  refine max_le dl ((div_le_iff₀ (denom_pos u0 uz z1)).mpr ?_)
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hm]

private theorem weightedLoss {D Q t l b μ : ℚ} (tp : 0 < t)
    (dp : 0 < D) (qp : 0 < Q) (te : t = D*Q*(Q+μ))
    (bu : D*Q*b + l^2 ≤ D*Q*(t^2+Q*l)) :
    b ≤ t * ((Q+μ)*(D*Q-(l/t)^2)+Q*(l/t)) := by
  have h : b ≤ t^2+Q*l-l^2/(D*Q) := by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith
  refine h.trans_eq ?_
  have hμ : Q+μ = t/(D*Q) := (eq_div_iff (by positivity)).mpr (by linarith)
  rw [hμ]
  field_simp
  ring

private theorem scaleLoss {Q D z w μ δ : ℚ} (qp : 0 < Q) (q4 : 4 ≤ Q) (dp : Q+3 ≤ D)
    (defz : z*(Q+1) = D-(Q+1)) (z0 : 0 < z) (z1 : z < 1)
    (lw : 0 ≤ w) (up : w ≤ Q+1) (hm : μ ≤ Q+1-Q*z)
    (gap : min z (1-z)*((Q+1)-w) ≤ (Q+1)*δ) :
    (Q+μ)*(D*Q-w^2)+Q*w ≤ (Q+1)*Q^2 *
       ((2-z+1/Q)*(z-1/Q+2*(1+1/Q)*δ/min z (1-z))+1/Q) := by
  let R := Q+1
  let u := 1/Q
  let γ := min z (1-z)
  have gp : 0 < γ := lt_min z0 (by linarith)
  have wp : 0 ≤ D*Q-w^2 := by nlinarith [mul_le_mul_of_nonneg_right dp qp.le, mul_nonneg (sub_nonneg.mpr up) (show 0 ≤ Q+1+w by linarith)]
  have pos : 0 ≤ Q*(2-z+u) := by
    have hu : 0 < u := by unfold u; positivity
    apply mul_nonneg qp.le
    linarith
  have hm' : Q+μ ≤ Q*(2-z+u) := by
    unfold u
    rw [mul_add,mul_one_div_cancel qp.ne']
    linarith
  have gw : R-w ≤ R*δ/γ := (le_div_iff₀ gp).mpr (by rw [mul_comm]; exact gap)
  have h2 : D*Q-w^2 ≤ R*Q*(z-u+2*(1+u)*δ/γ) := by
    have key : D*Q-R^2 = R*Q*(z-u) := by
      unfold R u
      rw [mul_sub,mul_assoc (Q+1) Q (1/Q), mul_one_div_cancel qp.ne']
      linarith only [congrArg (fun x => x*Q) defz]
    calc
      D*Q-w^2 ≤ (D*Q-R^2) + 2*R*(R-w) := by nlinarith [sq_nonneg (w-R)]
      _ ≤ (D*Q-R^2) + 2*R*(R*δ/γ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left gw (by unfold R; positivity)) _
      _ = _ := by
        rw [key]
        unfold u R
        field_simp
  calc
    _ ≤ Q*(2-z+u)*(R*Q*(z-u+2*(1+u)*δ/γ))+Q*R :=
      add_le_add (mul_le_mul hm' h2 wp pos) (mul_le_mul_of_nonneg_left up qp.le)
    _ = _ := by
      unfold R u γ
      field_simp

theorem improvement {q d : ℕ} {t l a b μ : ℚ}
    (hq : 4 ≤ q) (big : q+3 ≤ d) (low : d ≤ 2*q+1)
    (tp : 0 < t) (lnn : 0 ≤ l) (lle : l ≤ ((q:ℚ)+1)*t)
    (ae : t*q*(μ-1) ≤ a) (te : t = (d:ℚ)*q*(q+μ))
    (au : ((q:ℚ)+1)*a ≤ (q:ℚ)^2*((1-p q d)*((q:ℚ)+1)*t -
      min (p q d) (1-p q d)*(((q:ℚ)+1)*t-l)))
    (ab : ((q:ℚ)+1)*a ≤ (1-p q d)*b)
    (bu : (d:ℚ)*q*b + l^2 ≤ (d:ℚ)*q*(t^2+q*l)) :
    a ≤ (q:ℚ)^2*(1-p q d-eps q d)*t := by
  let Q : ℚ := q
  let D : ℚ := d
  let z := p q d
  let R := Q+1
  let γ := min z (1-z)
  let δ := 1-z-a/(Q^2*t)
  have q4 : 4 ≤ Q := by unfold Q; exact_mod_cast hq
  have qp : 0 < Q := by linarith
  have rp : 0 < R := by unfold R; linarith
  have dl : Q+3 ≤ D := by unfold Q D; exact_mod_cast big
  have dp : 0 < D := by linarith
  obtain ⟨u0,uz,z1⟩ : 0 < 1 / Q ∧ 1/Q ≤ z ∧ z < 1 := rangeP hq big low
  have z0 := u0.trans_le uz
  have zp : 0 < 1-z := by linarith
  have gp : 0 < γ := lt_min z0 zp
  have ra : R*a ≤ Q^2*((1-z)*R*t-γ*(R*t-l)) := au
  have defz : z*(Q+1) = D-(Q+1) := div_mul_cancel₀ _ rp.ne'
  have gap : γ*(R-l/t) ≤ R*δ := by
    unfold δ
    field_simp
    linarith only [ra]
  have up : l/t ≤ R := (div_le_iff₀ tp).mpr lle
  have d0 : 0 ≤ δ := nonneg_of_mul_nonneg_right
    ((mul_nonneg gp.le (sub_nonneg.mpr up)).trans gap) rp
  have de : a = Q^2*t*(1-z-δ) := by
    unfold δ
    rw [sub_sub_cancel, mul_div_cancel₀ _ (by positivity)]
  have mp : μ ≤ Q+1-Q*z := by
    have lowa : t*Q*(μ-1) ≤ a := ae
    apply le_of_mul_le_mul_left _ (show 0 < t*Q by positivity)
    linarith only [lowa, de, mul_nonneg (show 0 ≤ Q^2*t by positivity) d0]
  have bl := (weightedLoss tp dp qp te bu).trans
    (mul_le_mul_of_nonneg_left (scaleLoss qp q4 dl defz z0 z1 (div_nonneg lnn tp.le)
      up mp gap) tp.le)
  have cl : 1-δ/(1-z) ≤ (2-z+1/Q)*(z-1/Q+2*(1+1/Q)*δ/γ)+1/Q := by
    have a1 : R*a ≤ (1-z)*b := ab
    have comb := a1.trans (mul_le_mul_of_nonneg_left bl zp.le)
    apply le_of_mul_le_mul_left _ (show 0 < (1-z)*t*(R*Q^2) by positivity)
    rw [de] at comb
    have cc : (1-z)*t*(R*Q^2)*(1-δ/(1-z)) = R*(Q^2*t*(1-z-δ)) := by
      field_simp
    rw [cc]
    exact comb.trans_eq (by unfold R γ; ring)
  have upper : eps q d ≤ δ := by
    simp only [eps, ite_eq_right (not_lt.mpr big)]
    exact finishLoss u0 uz z1 d0 cl
  change a ≤ Q^2*(1-z-eps q d)*t
  linarith only [de, mul_le_mul_of_nonneg_left upper (show 0 ≤ Q^2*t by positivity)]

#print axioms improvement
end Uniform
