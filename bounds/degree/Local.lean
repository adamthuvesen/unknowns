import degree.Cells

/-! From the integer test on a pair of cells to the inequality on all of it. -/

noncomputable section
namespace Hexagon.Degree
set_option maxHeartbeats 4000000

/-- The real vector behind a `Side`. -/
@[ext] structure Vec where
  h : ℝ
  x : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  f0 : ℝ
  f1 : ℝ
  f2 : ℝ
  f3 : ℝ
  f4 : ℝ
  f5 : ℝ
  g0 : ℝ
  g1 : ℝ
  g2 : ℝ

def Side.val (U : Side) : Vec :=
  ⟨U.h, U.x.val, U.u, U.v, U.w, U.f0.val, U.f1.val, U.f2.val, U.f3.val, U.f4.val, U.f5.val,
    U.g0.val, U.g1.val, U.g2.val⟩

/-- The scaled local inequality, bilinear in the two ends of the edge. -/
def form (U V : Vec) (i o j q : ℝ) : ℝ :=
  1000*U.u*V.u + 270*(U.v*i+U.w*o)*V.u + 270*U.u*(V.v*j+V.w*q)
    - 431*(U.v*i+U.w*o)*(V.v*j+V.w*q)
    + V.h*(U.f0+U.f1*i+U.f2*o+U.f3*i^2+U.f4*i*o+U.f5*o^2)
    + U.h*(V.f0+V.f1*j+V.f2*q+V.f3*j^2+V.f4*j*q+V.f5*q^2)
    + V.x*(U.g0+U.g1*i+U.g2*o) + U.x*(V.g0+V.g1*j+V.g2*q)

theorem test_sound {U V : Side} {l1 l2 l3 l4 : Nat} (t : test U V l1 l2 l3 l4 = true)
    {i o j q : ℝ} (hi : i^2 ≤ 1) (ho : o^2 ≤ 1) (hj : j^2 ≤ 1) (hq : q^2 ≤ 1) :
    0 ≤ form U.val V.val i o j q := by
  have h := pos5_sound t 1 i o j q
  have s1 := mul_nonneg (by positivity : (0:ℝ) ≤ 7812500*(U.h*V.h)*l1) (sub_nonneg.mpr hi)
  have s2 := mul_nonneg (by positivity : (0:ℝ) ≤ 7812500*(U.h*V.h)*l2) (sub_nonneg.mpr ho)
  have s3 := mul_nonneg (by positivity : (0:ℝ) ≤ 7812500*(U.h*V.h)*l3) (sub_nonneg.mpr hj)
  have s4 := mul_nonneg (by positivity : (0:ℝ) ≤ 7812500*(U.h*V.h)*l4) (sub_nonneg.mpr hq)
  simp only [Z.val_norm, Z.val_sub, Z.val_add, Z.val_scale, Z.val_mul, Z.val_nat,
    Z.val_diff, Nat.cast_zero, Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h
  unfold form Side.val
  dsimp only
  linarith only [h,s1,s2,s3,s4]

/-- The Bernstein weights, of degree two in t and one in u. -/
def avg (t u : ℝ) (f : Pos → Bool → ℝ) : ℝ :=
  (1-u)*((1-t)^2*f .lo false + t*(1-t)*f .mid false + t^2*f .hi false) +
  u*((1-t)^2*f .lo true + t*(1-t)*f .mid true + t^2*f .hi true)

theorem avg_nonneg {t u : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    {f : Pos → Bool → ℝ} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ avg t u f := by
  have t' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have u' : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  have := ht.1
  have := hu.1
  have := h .lo false
  have := h .mid false
  have := h .hi false
  have := h .lo true
  have := h .mid true
  have := h .hi true
  unfold avg
  positivity

def Vec.avg (t u : ℝ) (U : Pos → Bool → Vec) : Vec :=
  let a := fun f : Vec → ℝ => Degree.avg t u fun i j => f (U i j)
  ⟨a Vec.h, a Vec.x, a Vec.u, a Vec.v, a Vec.w, a Vec.f0, a Vec.f1, a Vec.f2, a Vec.f3,
    a Vec.f4, a Vec.f5, a Vec.g0, a Vec.g1, a Vec.g2⟩

theorem form_left (t u : ℝ) (U : Pos → Bool → Vec) (V : Vec) (i o j q : ℝ) :
    form (Vec.avg t u U) V i o j q = avg t u fun a b => form (U a b) V i o j q := by
  unfold form Vec.avg avg
  ring

theorem form_right (t u : ℝ) (U : Vec) (V : Pos → Bool → Vec) (i o j q : ℝ) :
    form U (Vec.avg t u V) i o j q = avg t u fun a b => form U (V a b) i o j q := by
  unfold form Vec.avg avg
  ring

/-- Bilinear interpolation, for the imbalance, the degree and T. -/
def mid (t a b : ℝ) := (1-t)*a + t*b

variable (C : Cell) (t u : ℝ)

def Cell.x : ℝ := mid t C.a0 C.a1 / 20 - 1
def Cell.r : ℝ := mid u C.r0 C.r1 / 100
def Cell.k : ℝ := mid u C.k0 C.k1 / 100000
def Cell.T (f : Nat) : ℝ :=
  mid u (mid t (C.t f false false).val (C.t f true false).val)
    (mid t (C.t f false true).val (C.t f true true).val) / 100000
def Cell.S (f : Nat) : ℝ := avg t u (fun i j => (C.s f i j).val) / 100000

/-- The end terms at the tail and the head of an edge, before scaling. -/
def tailVec : Vec :=
  let x := C.x t
  let r := C.r u
  let T := C.T t u
  let R := C.S t u
  ⟨1, 20*x, 2000*r*(3-x), 4000*r*(1-x), 2000*r*(1+x),
    1.6e10*((1-x)*T 0 + (2.4804-0.6*x)*C.k u/2 - (2.4804+1.2189)),
    1.6e10*((1-x)*T 1), 1.6e10*((1-x)*T 2 - R 0), 1.6e10*((1-x)*T 3),
    1.6e10*((1-x)*T 4 - R 1), 1.6e10*((1-x)*T 5 - R 2),
    8e8*R 0, 8e8*R 1, 8e8*R 2⟩

def headVec : Vec :=
  let x := C.x t
  let r := C.r u
  let T := C.T t u
  let S := fun f => C.S t u (3+f)
  ⟨1, 20*x, 4000*r, 2000*r*(1-x), 2000*r*(1+x),
    1.6e10*((2.4804-0.6*x)*C.k u/2 - (1+x)*T 0),
    1.6e10*(-(1+x)*T 1 - S 0), 1.6e10*(-(1+x)*T 2), 1.6e10*(-(1+x)*T 3 - S 1),
    1.6e10*(-(1+x)*T 4 - S 2), 1.6e10*(-(1+x)*T 5),
    8e8*S 0, 8e8*S 1, 8e8*S 2⟩

variable {C t u}

theorem tail_avg (h0 : C.a0 ≤ 40) (h1 : C.a1 ≤ 40) :
    tailVec C t u = Vec.avg t u fun i j => (tail C i j).val := by
  have e0 : 300*C.a0 ≤ 30804 := by omega
  have e1 : 300*C.a1 ≤ 30804 := by omega
  have d0 : C.a0 ≤ 80 := by omega
  have d1 : C.a1 ≤ 80 := by omega
  ext <;>
  · simp only [tailVec, Vec.avg, avg, Side.val, tail, Cell.down, Cell.inv, Cell.x, Cell.r,
      Cell.k, Cell.T, Cell.S, mid, line, prod, pick, Z.val_norm, Z.val_add, Z.val_sub,
      Z.val_scale, Z.val_nat, Z.val_diff, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub h0, Nat.cast_sub h1, Nat.cast_sub e0,
      Nat.cast_sub e1, Nat.cast_sub d0, Nat.cast_sub d1, Nat.cast_one]
    ring

theorem head_avg (h0 : C.a0 ≤ 40) (h1 : C.a1 ≤ 40) :
    headVec C t u = Vec.avg t u fun i j => (head C i j).val := by
  have e0 : 300*C.a0 ≤ 30804 := by omega
  have e1 : 300*C.a1 ≤ 30804 := by omega
  ext <;>
  · simp only [headVec, Vec.avg, avg, Side.val, head, Cell.up, Cell.inv, Cell.x, Cell.r,
      Cell.k, Cell.T, Cell.S, mid, line, prod, pick, Z.val_norm, Z.val_add, Z.val_sub,
      Z.val_scale, Z.val_nat, Z.val_diff, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub h0, Nat.cast_sub h1, Nat.cast_sub e0,
      Nat.cast_sub e1, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd]
    ring

theorem all_pos {f : Pos → Bool} (h : Pos.all f = true) (i : Pos) : f i = true := by
  simp only [Pos.all, Bool.and_eq_true] at h
  cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem all_sides {f : Bool → Bool} (h : sides f = true) (j : Bool) : f j = true := by
  simp only [sides, Bool.and_eq_true] at h
  cases j
  · exact h.1
  · exact h.2

theorem pair_sound {A B : Cell} {code : Nat} (ok : pair A B code = true)
    (A0 : A.a0 ≤ 40) (A1 : A.a1 ≤ 40) (B0 : B.a0 ≤ 40) (B1 : B.a1 ≤ 40)
    {t u t' u' i o j q : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (ht' : 0 ≤ t' ∧ t' ≤ 1) (hu' : 0 ≤ u' ∧ u' ≤ 1)
    (hi : i^2 ≤ 1) (ho : o^2 ≤ 1) (hj : j^2 ≤ 1) (hq : q^2 ≤ 1) :
    0 ≤ form (tailVec A t u) (headVec B t' u') i o j q := by
  rw [tail_avg A0 A1, head_avg B0 B1, form_left]
  refine avg_nonneg ht hu fun a b => ?_
  rw [form_right]
  refine avg_nonneg ht' hu' fun a' b' => ?_
  exact test_sound (all_sides (all_pos (all_sides (all_pos ok a) b) a') b') hi ho hj hq

/-- A line below the hyperbola. -/
theorem below (hk : C.k1 < C.k0) (hr : C.r0 < C.r1)
    (disc : ((C.k0*C.r1 : Int) - C.k1*C.r0)^2 ≤ 4*(C.k0-C.k1)*(C.r1-C.r0)*10000000) :
    C.k u * C.r u ≤ 1 := by
  have a : (0:ℝ) < C.k0-C.k1 := sub_pos.mpr (by exact_mod_cast hk)
  have d : (0:ℝ) < C.r1-C.r0 := sub_pos.mpr (by exact_mod_cast hr)
  have e : ((C.k0*C.r1 : ℝ) - C.k1*C.r0)^2 ≤ 4*(C.k0-C.k1)*(C.r1-C.r0)*10000000 := by
    exact_mod_cast disc
  have p := mul_pos a d
  have s := sq_nonneg (((C.k0*C.r1 : ℝ) - C.k1*C.r0) - 2*(C.k0-C.k1)*mid u C.r0 C.r1)
  have : (C.k0-C.k1 : ℝ)*(C.r1-C.r0) * (mid u C.k0 C.k1 * mid u C.r0 C.r1) ≤
      (C.k0-C.k1 : ℝ)*(C.r1-C.r0) * 10000000 := by
    unfold mid at s ⊢
    linarith only [s,e]
  have := le_of_mul_le_mul_left this p
  unfold Cell.k Cell.r
  linarith only [this]

#print axioms pair_sound
#print axioms below
end Hexagon.Degree
