import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

set_option maxHeartbeats 1500000
open Real Finset
namespace Hexagon
namespace Weighted
noncomputable section

structure Kind where
  x : ℝ
  i : ℝ
  o : ℝ
  hx : |x| ≤ 1
  hi : |i| ≤ 1
  ho : |o| ≤ 1

def H (u v : ℝ) := 1 + 0.19 * (u + v) - 0.56 * u * v
def g (x : ℝ) := 1 - 0.19*x
def mix (x a b : ℝ) := (1-x)/2*a + (1+x)/2*b
def L (X Y : Kind) :=
  mix X.x (2 * mix Y.x (H X.i Y.i) (H X.i Y.o)) (mix Y.x (H X.o Y.i) (H X.o Y.o))
def D (X Y : Kind) :=
  let a := (3-X.x)/2
  let l := X.i*(1-X.x)+X.o*(1+X.x)/2
  let p := (Y.i*(1-Y.x)+Y.o*(1+Y.x))/2
  g X.x * g Y.x * (a*(1+0.19*p)+l*(0.19-0.56*p))

theorem conditional (X Y : Kind) : D X Y = g X.x * g Y.x * L X Y := by
  unfold D L
  dsimp only
  congr 1
  unfold mix H
  ring

theorem Hbounds {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    0.06 ≤ H u v ∧ H u v ≤ 1.94 := by
  have huv : |u*v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hu hv (abs_nonneg _) zero_le_one).trans (by simp)
  have := abs_le.mp huv
  have := abs_le.mp hu
  have := abs_le.mp hv
  unfold H
  constructor <;> linarith

theorem gbounds {x : ℝ} (hx : |x| ≤ 1) : 0.81 ≤ g x ∧ g x ≤ 1.19 := by
  unfold g
  constructor <;> linarith [abs_le.mp hx]

theorem mix_ge {x a b t : ℝ} (hx : |x| ≤ 1) (ha : t ≤ a) (hb : t ≤ b) :
    t ≤ mix x a b := by
  unfold mix
  linarith only [mul_nonneg (by linarith [abs_le.mp hx] : 0 ≤ 1-x) (sub_nonneg.mpr ha),
    mul_nonneg (by linarith [abs_le.mp hx] : 0 ≤ 1+x) (sub_nonneg.mpr hb)]

theorem Dlower (X Y : Kind) : 0.03 ≤ D X Y := by
  have lo : 0.06 ≤ L X Y := by
    apply mix_ge X.hx
    · linarith only [mix_ge Y.hx (Hbounds X.hi Y.hi).1 (Hbounds X.hi Y.ho).1]
    · exact mix_ge Y.hx (Hbounds X.ho Y.hi).1 (Hbounds X.ho Y.ho).1
  rw [conditional]
  have hxy := mul_le_mul (gbounds X.hx).1 (gbounds Y.hx).1 (by norm_num)
    (by linarith [(gbounds X.hx).1])
  linarith only [mul_le_mul hxy lo (by norm_num) (by linarith only [hxy])]

theorem amgm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ ((a+b+c)/3)^3 := by
  linarith only [mul_nonneg (sq_nonneg (a-b)) (by positivity : 0 ≤ a+b+7*c),
    mul_nonneg (sq_nonneg (b-c)) (by positivity : 0 ≤ b+c+7*a),
    mul_nonneg (sq_nonneg (a-c)) (by positivity : 0 ≤ a+c+7*b)]

theorem stability {u q r : ℝ} (hu : 0.03 ≤ u) (hq : q^3 ≤ u) (hr : 0 ≤ r)
    {z : ℝ} (hz : z ≤ r^3) (hz' : z ≤ u) : q ≤ r + 20*(u-z) := by
  rcases le_total q r with h | h
  · linarith
  rcases le_total q 0.25 with hq' | hq'
  · have hr' : r^3 ≤ 0.25^3 := by gcongr; exact h.trans hq'
    linarith
  have h1 : 0.0625 ≤ q^2+q*r+r^2 := by
    nlinarith [mul_nonneg (hr.trans h) hr]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1), hz, hq, hz']


def T (X : Kind) :=
  (10350+21316*X.x+28356*X.i+428*X.o+1024*X.x^2-11825*X.x*X.i+3360*X.x*X.o
    -16593*X.i^2+1345*X.i*X.o+7690*X.o^2)/100000
def R (X : Kind) :=
  (11602+1054*X.x+1276*X.i+12843*X.o-7741*X.x^2-1304*X.x*X.i-557*X.x*X.o
    +X.i^2-46*X.i*X.o-10675*X.o^2)/100000
def S (X : Kind) :=
  (-16902+12380*X.x+26205*X.i+5231*X.o+10357*X.x^2+2039*X.x*X.i+5231*X.x*X.o
    -7352*X.i^2)/100000

def Q (X Y : Kind) :=
  1.052 + (1-X.x)/2*T X - (1+Y.x)/2*T Y + (Y.x-X.o)*R X + (X.x-Y.i)*S Y

theorem pointwise (X Y : Kind) {d e t w u z : ℝ} (hd : 0 < d) (he : 0 < e)
    (ht : 0 < t) (hw : 0 < w) (hu : 0 ≤ u) (hul : u ≤ L X Y)
    (herr : L X Y - u ≤ 4*z) (cert : Q X Y ^ 3 ≤ D X Y) :
    3*Q X Y ≤ w^2/t^2 * (d*e*u) + t/w * (g X.x/d + g Y.x/e) + 360*z := by
  have gx := gbounds X.hx
  have gy := gbounds Y.hx
  have hx : 0 < g X.x := by linarith
  have hy : 0 < g Y.x := by linarith
  let a := w^2/t^2 * (d*e*u)
  let b := t/w * (g X.x/d)
  let c := t/w * (g Y.x/e)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hp : a*b*c = g X.x*g Y.x*u := by
    unfold a b c
    field_simp
  have hle : a*b*c ≤ D X Y := by
    rw [hp,conditional]
    exact mul_le_mul_of_nonneg_left hul (by positivity)
  have diff : D X Y - a*b*c ≤ 6*z := by
    rw [hp,conditional, ← mul_sub]
    have ub := mul_le_mul gx.2 gy.2 hy.le (by norm_num)
    have hz : 0 ≤ z := by linarith
    linarith only [mul_le_mul ub herr (sub_nonneg.mpr hul) (by norm_num), hz]
  have h := stability (Dlower X Y) cert (by positivity : 0 ≤ (a+b+c)/3)
    (amgm ha hb hc) hle
  rw [mul_add (t/w)]
  change 3*Q X Y ≤ a+(b+c)+360*z
  linarith only [diff,h]

theorem normalized {n t μ : ℝ} (ht : 0 < t) (htn : t^3 = 2*n)
    (hμ : |μ| ≤ 1) :
    g μ^2/t^2 * (n^2*H μ μ) + t/g μ * (n*g μ) ≤ 3*n*t/2 := by
  have hw : 0 < g μ := by linarith [(gbounds hμ).1]
  have bound : H μ μ * g μ^2 ≤ 1 := by
    have m : (0.19*μ)^2 ≤ 1 := by nlinarith [abs_le.mp hμ |>.1, abs_le.mp hμ |>.2]
    calc
      _ ≤ (1+0.19*μ)^2 * g μ^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        unfold H
        nlinarith [sq_nonneg μ]
      _ = (1-(0.19*μ)^2)^2 := by unfold g; ring
      _ ≤ 1 := by nlinarith [sq_nonneg (0.19*μ)]
  rw [show t / g μ * (n*g μ) = t*n by field_simp]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg n), congrArg (fun x => n*x) htn]

#print axioms pointwise
#print axioms normalized

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]

def fiber (X : E → V) (w : E → ℝ) (v : V) :=
  ∑ e, if X e = v then w e else 0

def count (X : E → V) := fiber X (fun _ => 1)
def degree (X Y : E → V) (v : V) := count X v + count Y v

theorem fiberSum (X : E → V) (w : E → ℝ) (h : V → ℝ) :
    (∑ e, w e * h (X e)) = ∑ v, fiber X w v * h v := by
  unfold fiber
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

theorem incidence (X : E → V) (h : V → ℝ) :
    (∑ e, h (X e)) = ∑ v, count X v * h v := by
  simpa only [one_mul, count] using fiberSum X (fun _ => 1) h

structure Realizes (X Y : E → V) (F : V → Kind) : Prop where
  balance : ∀ v, count X v * (1-(F v).x) = count Y v * (1+(F v).x)
  outgoing : ∀ v, fiber X (fun e => (F (Y e)).x) v = count X v * (F v).o
  incoming : ∀ v, fiber Y (fun e => (F (X e)).x) v = count Y v * (F v).i

theorem centered (X : E → V) (f : E → ℝ) (m r : V → ℝ)
    (hm : ∀ v, fiber X f v = count X v * m v) :
    (∑ e, (f e - m (X e)) * r (X e)) = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [fiberSum X f r, incidence X (fun v => m v*r v)]
  simp only [hm,mul_assoc,sub_self]

theorem cancellation (X Y : E → V) (F : V → Kind) (h : Realizes X Y F) :
    (∑ e, Q (F (X e)) (F (Y e))) = (Fintype.card E : ℝ) * 1.052 := by
  have bal : (∑ e, (1-(F (X e)).x)/2*T (F (X e))) =
      ∑ e, (1+(F (Y e)).x)/2*T (F (Y e)) := by
    rw [incidence X (fun v => (1-(F v).x)/2*T (F v)),
      incidence Y (fun v => (1+(F v).x)/2*T (F v))]
    refine Finset.sum_congr rfl fun v _ => ?_
    linarith only [congrArg (fun u => u*T (F v)) (h.balance v)]
  have out := centered X (fun e => (F (Y e)).x) (fun v => (F v).o) (fun v => R (F v)) h.outgoing
  have inn := centered Y (fun e => (F (X e)).x) (fun v => (F v).i) (fun v => S (F v)) h.incoming
  unfold Q
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, out, inn]
  linarith only [bal]

theorem margins (X Y : E → V) (F : V → Kind) :
    (∑ e, (g (F (X e)).x / degree X Y (X e) + g (F (Y e)).x / degree X Y (Y e))) ≤
      ∑ v, g (F v).x := by
  let r := fun v => g (F v).x / degree X Y v
  rw [Finset.sum_add_distrib, incidence X r, incidence Y r, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← add_mul]
  change degree X Y v * (g (F v).x / degree X Y v) ≤ g (F v).x
  by_cases h : degree X Y v = 0
  · rw [h,zero_mul]
    linarith [(gbounds (F v).hx).1]
  · field_simp; exact le_rfl

#print axioms cancellation
#print axioms margins

omit [DecidableEq V] in
theorem mean_bounds (F : V → Kind) {μ n : ℝ} (hn : (Fintype.card V : ℝ) = n)
    (hn' : 0 < n) (hm : ∑ v, (F v).x = n*μ) :
    |μ| ≤ 1 ∧ (∑ v, g (F v).x) = n*g μ ∧
      (∑ v, ∑ w, H (F v).x (F w).x) = n^2*H μ μ := by
  refine ⟨?_,?_,?_⟩
  · have a := Finset.sum_le_sum (s:=Finset.univ) fun v _ => (abs_le.mp (F v).hx).1
    have b := Finset.sum_le_sum (s:=Finset.univ) fun v _ => (abs_le.mp (F v).hx).2
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hn,hm] at a b
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ hn' <;> linarith
  · simp only [g,Finset.sum_sub_distrib, ← Finset.mul_sum, hm,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
    ring
  · simp only [H,Finset.sum_sub_distrib,Finset.sum_add_distrib, ← Finset.mul_sum, hm,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, ← Finset.sum_mul]
    ring

omit [DecidableEq V] in
theorem endpoint_count (F : V → Kind) (A : E → ℝ) (mass : E → V → V → ℝ)
    (paths : ∀ e, A e = ∑ v, ∑ w, mass e v w * H (F v).x (F w).x)
    (cap : ∀ v w, (∑ e, mass e v w) + (∑ e, mass e w v) ≤ 2) :
    (∑ e, A e) ≤ ∑ v, ∑ w, H (F v).x (F w).x := by
  let C := fun v w => (∑ e, mass e v w)*H (F v).x (F w).x
  have eq : (∑ e, A e) = ∑ v, ∑ w, C v w := by
    simp only [paths, C, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
  have eq' : (∑ e, A e) = ∑ v, ∑ w, C w v := eq.trans Finset.sum_comm
  have le : (∑ v, ∑ w, (C v w + C w v)) ≤ ∑ v, ∑ w, 2 * H (F v).x (F w).x := by
    apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro w _
    have hs : H (F w).x (F v).x = H (F v).x (F w).x := by unfold H; ring
    unfold C
    rw [hs, ← add_mul]
    exact mul_le_mul_of_nonneg_right (cap v w) (by linarith [(Hbounds (F v).hx (F w).hx).1])
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at le
  linarith only [le,eq,eq']

omit [Fintype V] in
theorem count_endpoint (X : E → V) (e : E) : 1 ≤ count X (X e) := by
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun a => if X a = X e then (1:ℝ) else 0)
    (fun a _ => by split <;> norm_num) (Finset.mem_univ e)
  simpa only [ite_true,count,fiber] using h

omit [Fintype V] in
theorem count_nonneg (X : E → V) (v : V) : 0 ≤ count X v := by
  exact Finset.sum_nonneg fun a _ => by split <;> norm_num

#print axioms mean_bounds
#print axioms endpoint_count

/-- Each directed edge contributes the weighted sum of its good paths,
divided by the product of the two degrees. The last term records the
exact loss from discarded walks. -/
theorem weighted (X Y : E → V) (F : V → Kind) (h : Realizes X Y F)
    (cert : ∀ A B, Q A B ^ 3 ≤ D A B)
    {t n : ℝ} (hn : (Fintype.card V : ℝ) = n) (ht : 0 < t) (htn : t^3 = 2*n)
    (G : E → ℝ) (hg : ∀ e, 0 ≤ G e ∧ G e ≤ L (F (X e)) (F (Y e)))
    (paths : (∑ e, degree X Y (X e) * degree X Y (Y e) * G e) ≤
      ∑ v, ∑ w, H (F v).x (F w).x) :
    (Fintype.card E : ℝ) * 1.052 ≤ n*t/2 + 30*(∑ e, (L (F (X e)) (F (Y e)) - G e)) := by
  have hn' : 0 < n := by linarith only [htn, (by positivity : 0 < t^3)]
  let μ := (∑ v, (F v).x)/n
  have hm : ∑ v, (F v).x = n*μ := by unfold μ; field_simp
  obtain ⟨hb, hgμ, hH⟩ := mean_bounds F hn hn' hm
  have hw : 0 < g μ := by linarith only [(gbounds hb).1]
  have local_bound (e : E) := pointwise (F (X e)) (F (Y e))
    (d := degree X Y (X e)) (e := degree X Y (Y e))
    (by unfold degree; linarith only [count_endpoint X e, count_nonneg Y (X e)])
    (by unfold degree; linarith only [count_endpoint Y e, count_nonneg X (Y e)])
    ht hw (hg e).1 (hg e).2
    (z := (L (F (X e)) (F (Y e)) - G e)/4) (by linarith only) (cert _ _)
  have total := Finset.sum_le_sum (s:=Finset.univ) fun e _ => local_bound e
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    cancellation X Y F h] at total
  have h1 := mul_le_mul_of_nonneg_left (paths.trans_eq hH)
    (by positivity : 0 ≤ g μ^2/t^2)
  have h2 := mul_le_mul_of_nonneg_left ((margins X Y F).trans_eq hgμ)
    (by positivity : 0 ≤ t/g μ)
  rw [Finset.sum_add_distrib] at h2
  linarith only [total,h1,h2,normalized ht htn hb]

theorem rounding {r t n : ℝ} (htn : t^3 = 2*n) (hr : 0 < r)
    (hrn : r^3 = n) : n*t/2 ≤ 1.052*(0.598822*n*r) := by
  have hn : 0 < n := hrn ▸ by positivity
  have ub : t ≤ 2*1.052*0.598822*r := by
    by_contra! h
    have hh : (2*1.052*0.598822*r)^3 < t^3 := by gcongr
    linarith only [hh,htn,hrn,hn]
  linarith only [mul_le_mul_of_nonneg_left ub hn.le]

#print axioms weighted
#print axioms rounding

/-- Multiplicity of the directed edge v → w. -/
def arc (X Y : E → V) (v w : V) := fiber X (fun e => if Y e = w then 1 else 0) v

theorem arc_sum (X Y : E → V) (v : V) (f : V → ℝ) :
    (∑ w, arc X Y v w * f w) = fiber X (fun e => f (Y e)) v := by
  unfold arc fiber
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : X i = v <;> simp [hi,ite_mul]

theorem arc_affine (X Y : E → V) (F : V → Kind) (v : V) (m a b : ℝ)
    (hm : fiber X (fun e => (F (Y e)).x) v = count X v * m) :
    (∑ w, arc X Y v w * (a + b * (F w).x)) = count X v * (a + b*m) := by
  have one := arc_sum X Y v (fun _ => 1)
  simp only [mul_one] at one
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [one]
  have eq : (∑ w, arc X Y v w * (b*(F w).x)) = b * (count X v * m) := by
    rw [← hm, ← arc_sum X Y v (fun w => (F w).x), Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [eq]
  unfold count
  ring

def neighborhood (X Y : E → V) (k : ℝ) (v w : V) :=
  k * arc Y X v w + arc X Y v w

theorem local_affine (X Y : E → V) (F : V → Kind) (h : Realizes X Y F)
    (v : V) (k : ℝ) (f : ℝ → ℝ) (a b : ℝ) (hf : ∀ t, f t = a+b*t) :
    (∑ w, neighborhood X Y k v w * f (F w).x) =
      degree X Y v * mix (F v).x (k*f (F v).i) (f (F v).o) := by
  simp only [hf,neighborhood, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [arc_affine Y X F v _ a b (h.incoming v), arc_affine X Y F v _ a b (h.outgoing v)]
  unfold degree mix
  linarith only [congrArg (fun z => z*(k*(a+b*(F v).i)-(a+b*(F v).o))) (h.balance v)]

def allMass (X Y : E → V) (e : E) (v w : V) :=
  neighborhood X Y 2 (X e) v * neighborhood X Y 1 (Y e) w

theorem full_paths (X Y : E → V) (F : V → Kind) (h : Realizes X Y F) (e : E) :
    (∑ v, ∑ w, allMass X Y e v w * H (F v).x (F w).x) =
      degree X Y (X e) * degree X Y (Y e) * L (F (X e)) (F (Y e)) := by
  let B := F (Y e)
  let f := fun u => mix B.x (H u B.i) (H u B.o)
  have inner (v : V) :
      (∑ w, allMass X Y e v w * H (F v).x (F w).x) =
        neighborhood X Y 2 (X e) v * (degree X Y (Y e) * f (F v).x) := by
    have hh := local_affine X Y F h (Y e) 1 (H (F v).x)
      (1+0.19*(F v).x) (0.19-0.56*(F v).x) (by intro t; unfold H; ring)
    simp only [one_mul] at hh
    simp only [allMass,mul_assoc, ← Finset.mul_sum]
    exact congrArg (fun z => neighborhood X Y 2 (X e) v * z) hh
  have outer := local_affine X Y F h (X e) 2 f (f 0) (f 1 - f 0)
    (by intro t; unfold f mix H; ring)
  simp only [inner, mul_left_comm (neighborhood X Y 2 (X e) _) (degree X Y (Y e)),
    ← Finset.mul_sum]
  rw [outer]
  unfold f B L
  ring

#print axioms full_paths

def choices (X Y : E → V) (e : E) := degree X Y (X e)*degree X Y (Y e)

omit [Fintype V] in
theorem choices_pos (X Y : E → V) (e : E) : 0 < choices X Y e := by
  apply mul_pos
  · unfold degree; linarith only [count_endpoint X e, count_nonneg Y (X e)]
  · unfold degree; linarith only [count_endpoint Y e, count_nonneg X (Y e)]

def good (X Y : E → V) (F : V → Kind) (A : E → V → V → ℝ) (e : E) :=
  (∑ v, ∑ w, A e v w * H (F v).x (F w).x) / choices X Y e

def lost (X Y : E → V) (A : E → V → V → ℝ) (e : E) :=
  (∑ v, ∑ w, (allMass X Y e v w - A e v w)) / choices X Y e

theorem losses (X Y : E → V) (F : V → Kind) (h : Realizes X Y F)
    (A : E → V → V → ℝ) (sub : ∀ e v w, 0 ≤ A e v w ∧ A e v w ≤ allMass X Y e v w)
    (e : E) :
    (0 ≤ good X Y F A e ∧ good X Y F A e ≤ L (F (X e)) (F (Y e))) ∧
    L (F (X e)) (F (Y e)) - good X Y F A e ≤ 2*lost X Y A e := by
  have hp := choices_pos X Y e
  have hs (v w : V) : 0 ≤ H (F v).x (F w).x := by
    linarith only [(Hbounds (F v).hx (F w).hx).1]
  have eq : L (F (X e)) (F (Y e)) =
      (∑ v, ∑ w, allMass X Y e v w * H (F v).x (F w).x) / choices X Y e := by
    rw [full_paths X Y F h]
    change _ = choices X Y e * _ / choices X Y e
    field_simp
  rw [eq]
  unfold good lost
  refine ⟨⟨div_nonneg ?_ hp.le, div_le_div_of_nonneg_right ?_ hp.le⟩, ?_⟩
  · exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (sub e v w).1 (hs v w)
  · exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_right (sub e v w).2 (hs v w)
  · rw [← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
    rw [← sub_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [(Hbounds (F v).hx (F w).hx).2])
      (sub_nonneg.mpr (sub e v w).2)

theorem root_exists {x : ℝ} (h : 0 < x) : ∃ t : ℝ, 0 < t ∧ t^3 = x := by
  refine ⟨exp (log x/3), Real.exp_pos _, ?_⟩
  rw [pow_succ, sq, ← Real.exp_add, ← Real.exp_add, show log x/3+log x/3+log x/3 = log x by ring,
    Real.exp_log h]

/-- A is the retained multiplicity, with paths whose first step
follows the orientation counted twice. The mass not retained costs
at most twice the discarded fraction, before summing over edges. -/
theorem finite_bound (X Y : E → V) (F : V → Kind) (h : Realizes X Y F)
    (cert : ∀ U W, Q U W ^ 3 ≤ D U W)
    (A : E → V → V → ℝ) (sub : ∀ e v w, 0 ≤ A e v w ∧ A e v w ≤ allMass X Y e v w)
    (cap : ∀ v w, (∑ e, A e v w) + (∑ e, A e w v) ≤ 2)
    {n r K : ℝ} (hn : (Fintype.card V : ℝ) = n) (hr : 0 < r) (hrn : r^3 = n)
    (bad : (∑ e, lost X Y A e) ≤ K*n) :
    (Fintype.card E : ℝ) ≤ 0.598822*n*r + 60*K*n := by
  have hn' : 0 < n := hrn ▸ by positivity
  obtain ⟨t,ht,htn⟩ := root_exists (by positivity : 0 < 2*n)
  have pathsum (e : E) : degree X Y (X e)*degree X Y (Y e)*good X Y F A e =
      ∑ v, ∑ w, A e v w * H (F v).x (F w).x := by
    change choices X Y e * (_ / choices X Y e) = _
    have := choices_pos X Y e
    field_simp
  have w := weighted X Y F h cert hn ht htn (good X Y F A)
    (fun e => (losses X Y F h A sub e).1) (endpoint_count F _ A pathsum cap)
  have err := Finset.sum_le_sum (s:=Finset.univ) fun e _ => (losses X Y F h A sub e).2
  rw [← Finset.mul_sum] at err
  have zero : 0 ≤ ∑ e, lost X Y A e := by
    exact Finset.sum_nonneg fun e _ => div_nonneg
      (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => sub_nonneg.mpr (sub e v u).2)
      (choices_pos X Y e).le
  linarith only [rounding htn hr hrn, w, err, zero, bad]

#print axioms losses
#print axioms finite_bound

theorem bounded_mean {a b : ℝ} (h : |a| ≤ b) : |a/b| ≤ 1 ∧ a = b*(a/b) := by
  rcases (abs_nonneg a).trans h |>.eq_or_lt with he | hp
  · have ha : a = 0 := by
      apply abs_nonpos_iff.mp
      exact h.trans_eq he.symm
    simp [ha]
  · rw [abs_div, abs_of_pos hp]
    exact ⟨(div_le_iff₀ hp).mpr (by simpa using h), by field_simp⟩

omit [Fintype V] in
theorem fiber_bound (X : E → V) (w : E → ℝ) (hw : ∀ e, |w e| ≤ 1) (v : V) :
    |fiber X w v| ≤ count X v := by
  unfold count fiber
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases h : X e = v <;> simp [h,hw e]

omit [Fintype V] in
theorem realizes_exists (X Y : E → V) : ∃ F, Realizes X Y F := by
  let f := fun v => (count X v - count Y v) / degree X Y v
  have hf (v : V) : |f v| ≤ 1 ∧ count X v - count Y v = degree X Y v * f v := by
    apply bounded_mean
    unfold degree
    rw [abs_le]
    constructor <;> linarith only [count_nonneg X v,count_nonneg Y v]
  let i := fun v => fiber Y (fun e => f (X e)) v / count Y v
  let o := fun v => fiber X (fun e => f (Y e)) v / count X v
  have hi (v : V) : |i v| ≤ 1 ∧ fiber Y (fun e => f (X e)) v = count Y v * i v :=
    bounded_mean (fiber_bound Y _ (fun e => (hf (X e)).1) v)
  have ho (v : V) : |o v| ≤ 1 ∧ fiber X (fun e => f (Y e)) v = count X v * o v :=
    bounded_mean (fiber_bound X _ (fun e => (hf (Y e)).1) v)
  refine ⟨fun v => ⟨f v, i v, o v, (hf v).1, (hi v).1, (ho v).1⟩, ?_, ?_, ?_⟩
  · intro v
    have eq := (hf v).2
    unfold degree at eq
    dsimp only
    linarith only [eq]
  · exact fun v => (ho v).2
  · exact fun v => (hi v).2

#print axioms realizes_exists
#print axioms conditional
end
end Weighted
end Hexagon
