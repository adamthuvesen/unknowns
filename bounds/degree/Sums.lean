import hexagon.Main

open Finset
open scoped Classical
noncomputable section
namespace Hexagon.Degree
open Weighted

set_option maxHeartbeats 1000000

/-- The end weight is 1 + c(u+v) - b u v and the coefficient is 0.59. -/
def c : ℝ := 0.27
def b : ℝ := 0.431
def rate : ℝ := 1 / (4 * 0.59 ^ 3)
def W (u v : ℝ) := 1 + c * (u + v) - b * u * v

/-- What the local inequality sees of a vertex. The new coordinate is
the degree divided by the average degree. -/
structure State extends Kind where
  deg : ℝ
  pos : 0 ≤ deg

def State.cap (X : State) := min X.deg 6

def L (X Y : Kind) :=
  let l := (1 - X.x) * X.i + (1 + X.x) / 2 * X.o
  let p := ((1 - Y.x) * Y.i + (1 + Y.x) * Y.o) / 2
  (3 - X.x) / 2 * (1 + c * p) + l * (c - b * p)

/-- The multipliers T, R and S vanish after summation. The function k is a
lower bound for the inverse degree. The numbers N, M and D define the
linear end terms. -/
structure Local (N M D : ℝ) (k T R S : State → ℝ) : Prop where
  inverse : ∀ X, k X * X.deg ≤ 1
  slope : |M| ≤ N
  total : ∀ x : ℝ, rate * W x x ≤ D + M * x
  edge : ∀ X Y : State, 0 ≤ X.cap * Y.cap * L X.toKind Y.toKind
    + (N - M * X.x) * k X / 2 + (N - M * Y.x) * k Y / 2 - (N + D)
    + (1 - X.x) * T X - (1 + Y.x) * T Y + (Y.x - X.o) * R X + (X.x - Y.i) * S Y

theorem Wbounds {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    0.029 ≤ W u v ∧ W u v ≤ 1.5 := by
  obtain ⟨a,a'⟩ := abs_le.mp hu
  obtain ⟨e,e'⟩ := abs_le.mp hv
  unfold W c b
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr a') (sub_nonneg.mpr e'),
      mul_nonneg (by linarith : 0 ≤ 1+u) (by linarith : 0 ≤ 1+v),
      mul_nonneg (sub_nonneg.mpr a') (by linarith : 0 ≤ 1+v),
      mul_nonneg (by linarith : 0 ≤ 1+u) (sub_nonneg.mpr e')]
  · nlinarith [mul_nonneg (sub_nonneg.mpr a') (sub_nonneg.mpr e'),
      mul_nonneg (by linarith : 0 ≤ 1+u) (by linarith : 0 ≤ 1+v),
      mul_nonneg (sub_nonneg.mpr a') (by linarith : 0 ≤ 1+v),
      mul_nonneg (by linarith : 0 ≤ 1+u) (sub_nonneg.mpr e')]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {adj arrow : V → V → Prop} {X Y : E → V}

theorem paths (F : V → Kind) (h : Realizes X Y F) (e : E) :
    (∑ v, ∑ w, allMass X Y e v w * W (F v).x (F w).x) =
      degree X Y (X e) * degree X Y (Y e) * L (F (X e)) (F (Y e)) := by
  let B := F (Y e)
  let f := fun u => mix B.x (W u B.i) (W u B.o)
  have inner (v : V) :
      (∑ w, allMass X Y e v w * W (F v).x (F w).x) =
        neighborhood X Y 2 (X e) v * (degree X Y (Y e) * f (F v).x) := by
    have hh := local_affine X Y F h (Y e) 1 (W (F v).x)
      (1+c*(F v).x) (c-b*(F v).x) (by intro t; unfold W; ring)
    simp only [one_mul] at hh
    simp only [allMass,mul_assoc, ← Finset.mul_sum]
    exact congrArg (fun z => neighborhood X Y 2 (X e) v * z) hh
  have outer := local_affine X Y F h (X e) 2 f (f 0) (f 1 - f 0)
    (by intro t; unfold f mix W; ring)
  simp only [inner, mul_left_comm (neighborhood X Y 2 (X e) _) (degree X Y (Y e)),
    ← Finset.mul_sum]
  rw [outer]
  unfold f B L mix W
  ring

omit [DecidableEq V] in
theorem edgeSum (ed : Edges adj arrow X Y) (f : V → V → ℝ) (nonneg : ∀ x y, 0 ≤ f x y) :
    (∑ e, f (X e) (Y e)) ≤ ∑ x, ∑ y, f x y := by
  have inj : Function.Injective (fun e => (X e, Y e)) := fun a e h =>
    ed.unique a e (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← Fintype.sum_prod_type']
  calc
    _ = ∑ p ∈ univ.map ⟨_, inj⟩, f p.1 p.2 := by rw [sum_map]; rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => nonneg p.1 p.2

theorem badTail (ed : Edges adj arrow X Y) :
    (∑ e, ∑ u, bad adj (X e) u (Y e)) ≤ 40 * (Fintype.card E : ℝ) := by
  have h := edgeSum ed (fun x y => ∑ u, bad adj x u y) fun _ _ =>
    sum_nonneg fun _ _ => nonnegativeFlag _
  have k := sum_le_sum (s:=univ) fun x _ => sum_comm.trans_le (badLocal ed x)
  rw [← mul_sum, ← sum_congr rfl fun x _ => deg_eq ed x, doubleCount ed] at k
  linarith only [h,k]

theorem badHead (ed : Edges adj arrow X Y) :
    (∑ e, ∑ v, bad adj (Y e) (X e) v) ≤ 40 * (Fintype.card E : ℝ) := by
  have h := edgeSum ed (fun x y => ∑ v, bad adj y x v) fun _ _ =>
    sum_nonneg fun _ _ => nonnegativeFlag _
  rw [sum_comm (f := fun x y => ∑ v, bad adj y x v)] at h
  have k := sum_le_sum (s:=univ) fun x _ => badLocal ed x
  rw [← mul_sum, ← sum_congr rfl fun x _ => deg_eq ed x, doubleCount ed] at k
  linarith only [h,k]

/-- The weights of all good paths, before degrees are capped. -/
theorem ends (ed : Edges adj arrow X Y) (F : V → Kind) :
    (∑ e, ∑ v, ∑ w, mass adj arrow (X e) (Y e) v w * W (F v).x (F w).x) ≤
      ∑ v, ∑ w, W (F v).x (F w).x := by
  let G := fun v w => (∑ e, mass adj arrow (X e) (Y e) v w) * W (F v).x (F w).x
  have eq : (∑ e, ∑ v, ∑ w, mass adj arrow (X e) (Y e) v w * W (F v).x (F w).x) =
      ∑ v, ∑ w, G v w := by
    simp only [G, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_comm
  have flip : (∑ v, ∑ w, G v w) = ∑ v, ∑ w, G w v := sum_comm
  have le : (∑ v, ∑ w, (G v w + G w v)) ≤ ∑ v, ∑ w, 2 * W (F v).x (F w).x := by
    refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
    have hs : W (F w).x (F v).x = W (F v).x (F w).x := by unfold W; ring
    unfold G
    rw [hs, ← add_mul]
    exact mul_le_mul_of_nonneg_right (capacity ed v w)
      (by linarith only [(Wbounds (F v).hx (F w).hx).1])
  simp only [sum_add_distrib, ← mul_sum] at le
  linarith only [le,eq,flip]

omit [Fintype V] in
theorem degree_pos (e : E) : 0 < degree X Y (X e) ∧ 0 < degree X Y (Y e) := by
  unfold degree
  constructor
  · linarith only [count_endpoint X e, count_nonneg Y (X e)]
  · linarith only [count_endpoint Y e, count_nonneg X (Y e)]

/-- Give a path through x and y the weight z(x) z(y), where z(v) is the
capped degree over the degree. Capping limits the loss from excluded walks. -/
theorem capped (ed : Edges adj arrow X Y) (F : V → Kind) (h : Realizes X Y F)
    {d : ℝ} (hd : 0 < d) :
    d^2 * (∑ e, min (degree X Y (X e) / d) 6 * min (degree X Y (Y e) / d) 6 *
      L (F (X e)) (F (Y e))) ≤
    (∑ v, ∑ w, W (F v).x (F w).x) + 1440 * d * Fintype.card E := by
  let q := degree X Y
  let r := fun v => min (q v / d) 6
  have one (e : E) : d^2 * (r (X e) * r (Y e) * L (F (X e)) (F (Y e))) ≤
      (∑ v, ∑ w, mass adj arrow (X e) (Y e) v w * W (F v).x (F w).x) +
      18 * d * ((∑ u, bad adj (X e) u (Y e)) + ∑ v, bad adj (Y e) (X e) v) := by
    obtain ⟨hx,hy⟩ := degree_pos (X:=X) (Y:=Y) e
    let good := ∑ v, ∑ w, mass adj arrow (X e) (Y e) v w * W (F v).x (F w).x
    let A := ∑ u, bad adj (X e) u (Y e)
    let B := ∑ v, bad adj (Y e) (X e) v
    have hA : 0 ≤ A := sum_nonneg fun _ _ => nonnegativeFlag _
    have hB : 0 ≤ B := sum_nonneg fun _ _ => nonnegativeFlag _
    have hg : 0 ≤ good := sum_nonneg fun v _ => sum_nonneg fun w _ =>
      mul_nonneg (retained ed e v w).1 (by linarith only [(Wbounds (F v).hx (F w).hx).1])
    have loss : q (X e) * q (Y e) * L (F (X e)) (F (Y e)) ≤
        good + 3 * (A * q (Y e) + q (X e) * B) := by
      rw [← paths F h e]
      have s : 3 * (A * q (Y e) + q (X e) * B) =
          ∑ u, ∑ v, 3 * (bad adj (X e) u (Y e) * adjW adj (Y e) v +
            adjW adj (X e) u * bad adj (Y e) (X e) v) := by
        simp only [← mul_sum, sum_add_distrib, ← sum_mul, deg_eq ed]
        rfl
      rw [s, ← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      have w := Wbounds (F u).hx (F v).hx
      have m := discard ed e u v
      have m' := (retained ed e u v).2
      linarith only [m, mul_nonneg (sub_nonneg.mpr m') (sub_nonneg.mpr w.2)]
    have cap (v : V) (hv : 0 < q v) : 0 < r v ∧ r v * d ≤ q v ∧ r v ≤ 6 := by
      refine ⟨lt_min (div_pos hv hd) (by norm_num), ?_, min_le_right _ _⟩
      exact (le_div_iff₀ hd).mp (min_le_left _ _)
    obtain ⟨xp,xq,x6⟩ := cap _ hx
    obtain ⟨yp,yq,y6⟩ := cap _ hy
    let zx := r (X e) * d / q (X e)
    let zy := r (Y e) * d / q (Y e)
    have hzx : 0 ≤ zx ∧ zx ≤ 1 := ⟨by positivity, (div_le_one hx).mpr xq⟩
    have hzy : 0 ≤ zy ∧ zy ≤ 1 := ⟨by positivity, (div_le_one hy).mpr yq⟩
    have ex : zx * q (X e) = r (X e) * d := div_mul_cancel₀ _ hx.ne'
    have ey : zy * q (Y e) = r (Y e) * d := div_mul_cancel₀ _ hy.ne'
    have hz : zx * zy ≤ 1 := (mul_le_of_le_one_left hzy.1 hzx.2).trans hzy.2
    have main := mul_le_mul_of_nonneg_left loss (mul_nonneg hzx.1 hzy.1)
    have t1 : zx * (A * (zy * q (Y e))) ≤ A * (6 * d) := by
      rw [ey]
      calc
        _ ≤ 1 * (A * (r (Y e) * d)) := mul_le_mul_of_nonneg_right hzx.2 (by positivity)
        _ ≤ _ := by rw [one_mul]; gcongr
    have t2 : zy * (B * (zx * q (X e))) ≤ B * (6 * d) := by
      rw [ex]
      calc
        _ ≤ 1 * (B * (r (X e) * d)) := mul_le_mul_of_nonneg_right hzy.2 (by positivity)
        _ ≤ _ := by rw [one_mul]; gcongr
    have g1 := mul_le_mul_of_nonneg_right hz hg
    have eq : zx * zy * (q (X e) * q (Y e) * L (F (X e)) (F (Y e))) =
        d^2 * (r (X e) * r (Y e) * L (F (X e)) (F (Y e))) := by
      calc
        _ = (zx * q (X e)) * (zy * q (Y e)) * L (F (X e)) (F (Y e)) := by ring
        _ = _ := by rw [ex,ey]; ring
    rw [eq] at main
    change _ ≤ good + 18 * d * (A + B)
    linarith only [main,t1,t2,g1]
  have total := sum_le_sum (s:=univ) fun e _ => one e
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib] at total
  have a := mul_le_mul_of_nonneg_left (add_le_add (badTail ed) (badHead ed))
    (by positivity : 0 ≤ 18*d)
  have e := ends ed F
  change d^2 * (∑ e, r (X e) * r (Y e) * L (F (X e)) (F (Y e))) ≤ _
  linarith only [total,a,e]

/-- Sum the local inequality. The multipliers cancel at each vertex. -/
theorem summed (F : V → Kind) (h : Realizes X Y F) {N M D : ℝ} {k T R S : State → ℝ}
    (loc : Local N M D k T R S) {d μ : ℝ} (hd : 0 < d)
    (avg : d * Fintype.card V = 2 * Fintype.card E)
    (mean : ∑ v, (F v).x = Fintype.card V * μ) :
    Fintype.card E * (D + M * μ) ≤
      ∑ e, min (degree X Y (X e) / d) 6 * min (degree X Y (Y e) / d) 6 *
        L (F (X e)) (F (Y e)) := by
  have dn (v : V) : 0 ≤ degree X Y v := add_nonneg (count_nonneg _ _) (count_nonneg _ _)
  let s : V → State := fun v => ⟨F v, degree X Y v / d, div_nonneg (dn v) hd.le⟩
  let g : V → ℝ := fun v => (N - M * (F v).x) * k (s v) / 2
  have all := sum_nonneg (s:=univ) fun e (_ : e ∈ univ) => loc.edge (s (X e)) (s (Y e))
  have bal : (∑ e, (1-(F (X e)).x)*T (s (X e))) = ∑ e, (1+(F (Y e)).x)*T (s (Y e)) := by
    rw [incidence X (fun v => (1-(F v).x)*T (s v)), incidence Y (fun v => (1+(F v).x)*T (s v))]
    refine sum_congr rfl fun v _ => ?_
    linarith only [congrArg (fun u => u*T (s v)) (h.balance v)]
  have out := centered X (fun e => (F (Y e)).x) (fun v => (F v).o) (fun v => R (s v)) h.outgoing
  have inn := centered Y (fun e => (F (X e)).x) (fun v => (F v).i) (fun v => S (s v)) h.incoming
  have ends : (∑ e, g (X e)) + (∑ e, g (Y e)) ≤ Fintype.card E * (N - M * μ) := by
    rw [incidence X g, incidence Y g, ← sum_add_distrib]
    calc
      _ ≤ ∑ v, d / 2 * (N - M * (F v).x) := by
        refine sum_le_sum fun v _ => ?_
        have pos : 0 ≤ N - M * (F v).x := by
          have := (le_abs_self (M * (F v).x)).trans_eq (abs_mul _ _)
          have := mul_le_mul loc.slope (F v).hx (abs_nonneg _) ((abs_nonneg _).trans loc.slope)
          linarith
        have inv : k (s v) * degree X Y v ≤ d := by
          have := loc.inverse (s v)
          change k (s v) * (degree X Y v / d) ≤ 1 at this
          rwa [← mul_div_assoc, div_le_one hd] at this
        have := mul_le_mul_of_nonneg_left inv pos
        change count X v * _ + count Y v * _ ≤ _
        unfold g
        unfold degree at this
        linarith only [this]
      _ = _ := by
        rw [← mul_sum, sum_sub_distrib, ← mul_sum, mean]
        simp only [sum_const, card_univ, nsmul_eq_mul]
        linear_combination (N - M*μ)/2 * avg
  change 0 ≤ ∑ e, (min (degree X Y (X e) / d) 6 * min (degree X Y (Y e) / d) 6 *
    L (F (X e)) (F (Y e)) + g (X e) + g (Y e) - (N + D) + (1-(F (X e)).x)*T (s (X e))
    - (1+(F (Y e)).x)*T (s (Y e)) + ((F (Y e)).x-(F (X e)).o)*R (s (X e))
    + ((F (X e)).x-(F (Y e)).i)*S (s (Y e))) at all
  rw [sum_add_distrib, sum_add_distrib, out, inn] at all
  simp only [sum_add_distrib, sum_sub_distrib, bal, sum_const, card_univ, nsmul_eq_mul] at all
  linarith only [all,ends]

theorem finish {n m r h : ℝ} (hr : 0 < r) (hrn : r^3 = n) (hm : 0 < m) (hh : 0.029 ≤ h)
    (count : (2*m/n)^2 * (m * (rate * h)) ≤ n^2 * h + 1440 * (2*m/n) * m) :
    m ≤ 0.59 * n * r + 21000 * n := by
  have hn : 0 < n := hrn ▸ by positivity
  obtain ⟨d,hd⟩ : ∃ d, d = 2*m/n := ⟨_,rfl⟩
  have md : m = n*d/2 := by rw [hd]; field_simp
  have dp : 0 < d := by rw [hd]; positivity
  rw [← hd, md] at count
  have hp : 0 < h := by linarith
  have key : rate * d^3 ≤ 2*n + 1440 * d^2 * (1000/29) := by
    have : n * h * (rate * d^3) ≤ n * h * (2*n + 1440 * d^2 * (1000/29)) := by
      have : n * d^2 * 1440 * 1 ≤ n * d^2 * 1440 * (h * (1000/29)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith only [hh]
      linarith only [this,count]
    exact le_of_mul_le_mul_left this (by positivity)
  by_contra! big
  rw [md] at big
  have big' : 1.18*r + 42000 < d := by
    have : n * (1.18*r + 42000) < n * d := by linarith only [big]
    exact lt_of_mul_lt_mul_left this hn.le
  have low : 1.18*r < d - 42000 := by linarith only [big']
  have sq : (1.18*r)^2 ≤ d^2 := by gcongr; linarith only [big']
  have cube : (1.18*r)^2 * (1.18*r) < d^2 * (d - 42000) :=
    mul_lt_mul' sq low (by positivity) (by positivity)
  unfold rate at key
  norm_num at key cube
  linarith only [key, cube, hrn, sq_nonneg d]

theorem orientedBound (ed : Edges adj arrow X Y) {N M D : ℝ} {k T R S : State → ℝ}
    (loc : Local N M D k T R S) {r : ℝ} (hr : 0 < r) (hrn : r^3 = (Fintype.card V : ℝ)) :
    (Fintype.card E : ℝ) ≤ 0.59 * Fintype.card V * r + 21000 * Fintype.card V := by
  obtain ⟨F,hF⟩ := realizes_exists X Y
  have hn : 0 < (Fintype.card V : ℝ) := hrn ▸ by positivity
  rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card E)).eq_or_lt with he | he
  · rw [← he]; positivity
  let μ := (∑ v, (F v).x) / Fintype.card V
  have mean : ∑ v, (F v).x = Fintype.card V * μ := by unfold μ; field_simp
  have hμ : |μ| ≤ 1 := (mean_bounds F rfl hn mean).1
  have hd : 0 < 2 * (Fintype.card E : ℝ) / Fintype.card V := by positivity
  have low := summed F hF loc hd (by field_simp) mean
  have high := capped ed F hF hd
  have weights : (∑ v, ∑ w, W (F v).x (F w).x) = (Fintype.card V : ℝ)^2 * W μ μ := by
    simp only [W, sum_sub_distrib, sum_add_distrib, ← mul_sum, mean, sum_const, card_univ,
      nsmul_eq_mul, ← sum_mul]
    ring
  rw [weights] at high
  refine finish hr hrn he (Wbounds hμ hμ).1 (le_trans ?_ high)
  refine mul_le_mul_of_nonneg_left (le_trans ?_ low) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (loc.total μ) he.le

omit [DecidableEq V] in
theorem graphBound (gr : GraphLaws adj) {N M D : ℝ} {k T R S : State → ℝ}
    (loc : Local N M D k T R S) {r : ℝ} (hr : 0 < r) (hrn : r^3 = (Fintype.card V : ℝ)) :
    (∑ x, ∑ y, adjW adj x y) / 2 ≤ 0.59 * Fintype.card V * r + 21000 * Fintype.card V := by
  obtain ⟨dir,ori,res⟩ := orientationExists gr
  let I := {p : V × V // dir p.1 p.2}
  have ed : Edges adj dir (fun p : I => p.val.1) (fun p : I => p.val.2) := by
    refine ⟨gr,ori,res,?_,?_⟩
    · intro e f a b
      exact Subtype.ext (Prod.ext a b)
    · intro x y
      exact ⟨fun h => ⟨⟨(x,y),h⟩,rfl,rfl⟩, by rintro ⟨e,rfl,rfl⟩; exact e.property⟩
  rw [doubleCount ed]
  linarith only [orientedBound ed loc hr hrn]

#print axioms graphBound
end Hexagon.Degree
