import degree.Local
import degree.Table

/-! The cells cover all imbalances and degrees, and so give the multipliers. -/

noncomputable section
namespace Hexagon.Degree
set_option maxHeartbeats 4000000

def xs : List Nat := [0, 15, 27, 40]
def rs : List Nat := [0, 25, 33, 43, 55, 67, 72, 77, 82, 87, 92, 97, 102, 108, 116, 130,
  160, 220, 340, 600]

def cellAt (m n : Nat) : Cell := cells.getD (3*m+n) c0

/-- Nineteen rows below degree six times the average, and one above. -/
private theorem layout : ∀ m < 20, ∀ n < 3,
    let C := cellAt m n
    3*m+n < cells.length ∧ C.a0 = xs.getD n 0 ∧ C.a1 = xs.getD (n+1) 0 ∧ C.r0 = rs.getD m 0 ∧
    if m = 19 then C.k0 = 0 ∧ C.k1 = 0 else
      C.r1 = rs.getD (m+1) 0 ∧ C.k1 < C.k0 ∧ C.r0 < C.r1 ∧
      ((C.k0*C.r1 : Int) - C.k1*C.r0)^2 ≤ 4*(C.k0-C.k1)*(C.r1-C.r0)*10000000 := by
  decide +kernel

private theorem small : ∀ n < 3, xs.getD n 0 < xs.getD (n+1) 0 ∧ xs.getD (n+1) 0 ≤ 40 := by
  decide

private theorem locate (f : Nat → Nat) (z : ℝ) (n : Nat) (lo : f 0 ≤ z) (hi : z ≤ f (n+1)) :
    ∃ k < n+1, (f k : ℝ) ≤ z ∧ z ≤ f (k+1) := by
  induction n with
  | zero => exact ⟨0, Nat.one_pos, lo, hi⟩
  | succ n ih =>
    rcases le_total z (f (n+1)) with h | h
    · obtain ⟨k,hk,r⟩ := ih h
      exact ⟨k, by omega, r⟩
    · exact ⟨n+1, by omega, h, hi⟩

private theorem interpolate {a b z : ℝ} (h : a < b) (lo : a ≤ z) (hi : z ≤ b) :
    ∃ t, (0 ≤ t ∧ t ≤ 1) ∧ mid t a b = z := by
  have d := sub_pos.mpr h
  refine ⟨(z-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr lo) d.le,
    (div_le_one d).mpr (by linarith only [hi])⟩, ?_⟩
  unfold mid
  field_simp
  ring

structure Place (X : State) where
  C : Cell
  t : ℝ
  u : ℝ
  mem : C ∈ cells
  small : C.a0 ≤ 40 ∧ C.a1 ≤ 40
  ht : 0 ≤ t ∧ t ≤ 1
  hu : 0 ≤ u ∧ u ≤ 1
  x : C.x t = X.x
  r : C.r u = X.cap
  k : C.k u * X.deg ≤ 1

private theorem place (X : State) : Nonempty (Place X) := by
  obtain ⟨x0,x1⟩ := abs_le.mp X.hx
  obtain ⟨n,hn,nl,nr⟩ := locate (fun k => xs.getD k 0) (20*X.x+20) 2
    (by norm_num [xs]; linarith) (by norm_num [xs]; linarith)
  have sm := small n hn
  obtain ⟨t,ht,xt⟩ := interpolate (by exact_mod_cast sm.1) nl nr
  have finish (m : Nat) (hm : m < 20) (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1)
      (r : (cellAt m n).r u = X.cap) (k : (cellAt m n).k u * X.deg ≤ 1) :
      Nonempty (Place X) := by
    obtain ⟨len,a0,a1,_⟩ := layout m hm n hn
    refine ⟨⟨cellAt m n, t, u, ?_, ?_, ht, hu, ?_, r, k⟩⟩
    · unfold cellAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem len, Option.getD_some]
      exact List.getElem_mem len
    · rw [a0,a1]
      exact ⟨sm.1.le.trans sm.2, sm.2⟩
    · unfold Cell.x
      rw [a0,a1,xt]
      ring
  rcases le_total 6 X.deg with big | low
  · obtain ⟨_,_,_,r0,k0,k1⟩ := layout 19 (by norm_num) n hn
    refine finish 19 (by norm_num) 0 ⟨le_rfl,zero_le_one⟩ ?_ ?_
    · unfold Cell.r mid State.cap
      rw [r0, min_eq_right big]
      norm_num [rs]
    · unfold Cell.k mid
      rw [k0,k1]
      norm_num
  · obtain ⟨m,hm,ml,mr⟩ := locate (fun k => rs.getD k 0) (100*X.deg) 18
      (by norm_num [rs]; exact X.pos) (by norm_num [rs]; linarith)
    obtain ⟨_,_,_,r0,rest⟩ := layout m (by omega) n hn
    rw [ite_eq_right (by omega)] at rest
    obtain ⟨r1,kk,rr,disc⟩ := rest
    rw [← r0] at ml
    rw [← r1] at mr
    obtain ⟨u,hu,ru⟩ := interpolate (by exact_mod_cast rr) ml mr
    have rd : (cellAt m n).r u = X.deg := by
      unfold Cell.r
      rw [ru]
      ring
    refine finish m (by omega) u hu ?_ ?_
    · rw [rd]
      exact (min_eq_left low).symm
    · rw [← rd]
      exact below kk rr disc

def at' (X : State) : Place X := (place X).some

def bound (X : State) : ℝ := (at' X).C.k (at' X).u
def quad (X : State) (f : Nat → ℝ) : ℝ :=
  f 0 + f 1*X.i + f 2*X.o + f 3*X.i^2 + f 4*X.i*X.o + f 5*X.o^2
def affine (X : State) (f : Nat → ℝ) : ℝ := f 0 + f 1*X.i + f 2*X.o
def multT (X : State) : ℝ := quad X ((at' X).C.T (at' X).t (at' X).u)
def multR (X : State) : ℝ := affine X ((at' X).C.S (at' X).t (at' X).u)
def multS (X : State) : ℝ := affine X fun f => (at' X).C.S (at' X).t (at' X).u (3+f)

theorem localInequality
    (rows : ∀ A ∈ cells, ∀ B ∈ cells, ∃ code, pair A B code = true) :
    Local 2.4804 0.6 1.2189 bound multT multR multS where
  inverse X := (at' X).k
  slope := by norm_num [abs_of_pos]
  total x := by
    unfold rate W c b
    norm_num
    nlinarith only [sq_nonneg (x - 0.055)]
  edge X Y := by
    let P := at' X
    let Q := at' Y
    obtain ⟨code,ok⟩ := rows P.C P.mem Q.C Q.mem
    have sq {z : ℝ} (h : |z| ≤ 1) : z^2 ≤ 1 := (sq_le_one_iff_abs_le_one z).mpr h
    have h := pair_sound ok P.small.1 P.small.2 Q.small.1 Q.small.2 P.ht P.hu Q.ht Q.hu
      (sq X.hi) (sq X.ho) (sq Y.hi) (sq Y.ho)
    unfold form tailVec headVec at h
    dsimp only at h
    rw [P.x, P.r, Q.x, Q.r] at h
    unfold bound multT multR multS quad affine L c b
    dsimp only
    change _ ≤ X.cap * Y.cap * _ + (_ - _) * P.C.k P.u / 2 + (_ - _) * Q.C.k Q.u / 2 - _
      + _ * (P.C.T P.t P.u 0 + P.C.T P.t P.u 1 * _ + P.C.T P.t P.u 2 * _ + P.C.T P.t P.u 3 * _
        + P.C.T P.t P.u 4 * _ * _ + P.C.T P.t P.u 5 * _)
      - _ * (Q.C.T Q.t Q.u 0 + Q.C.T Q.t Q.u 1 * _ + Q.C.T Q.t Q.u 2 * _ + Q.C.T Q.t Q.u 3 * _
        + Q.C.T Q.t Q.u 4 * _ * _ + Q.C.T Q.t Q.u 5 * _)
      + _ * (P.C.S P.t P.u 0 + P.C.S P.t P.u 1 * _ + P.C.S P.t P.u 2 * _)
      + _ * (Q.C.S Q.t Q.u (3+0) + Q.C.S Q.t Q.u (3+1) * _ + Q.C.S Q.t Q.u (3+2) * _)
    linarith only [h]

theorem row_mem {A : Cell} : ∀ {Bs : List Cell} {codes : List Nat},
    row A Bs codes = true → ∀ B ∈ Bs, ∃ code, pair A B code = true
  | [], _, _, _, h => absurd h List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [row] at h
  | B :: Bs, code :: codes, h, D, hD => by
    simp only [row, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hD with rfl | hD
    · exact ⟨code, h.1⟩
    · exact row_mem h.2 D hD

#print axioms localInequality
end Hexagon.Degree
