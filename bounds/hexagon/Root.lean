import hexagon.RootData
import hexagon.Weighted

open Hexagon.Weighted
namespace Hexagon.Grid
noncomputable section

set_option maxHeartbeats 4000000

private def ev (f : Idx → Idx → Idx → ℝ) (X : Kind) :=
  bez (fun x => bez (fun i => bez (fun o => f x i o)
    ((X.o+1)/2)) ((X.i+1)/2)) ((X.x+1)/2)

private def aX (X : Kind) := (3-X.x)/2
private def lX (X : Kind) := X.i*(1-X.x)+X.o*(1+X.x)/2
private def pX (X : Kind) := (X.i*(1-X.x)+X.o*(1+X.x))/2

private theorem pos_eval (X : Kind) :
    ev (fun x i o => (features x i o).pos) X =
      450*g X.x*(aX X + lX X) := by
  simp only [ev, bez, cubic, features, g,aX,lX]
  push_cast
  ring

private theorem neg_eval (X : Kind) :
    ev (fun x i o => (features x i o).neg) X =
      450*g X.x*(aX X - lX X) := by
  simp only [ev, bez, cubic, features, g,aX,lX]
  push_cast
  ring

private theorem high_eval (X : Kind) :
    ev (fun x i o => (features x i o).high) X =
      450*g X.x*(119 - 37*pX X) := by
  simp only [ev, bez, cubic, features, g,pX]
  push_cast
  ring

private theorem low_eval (X : Kind) :
    ev (fun x i o => (features x i o).low) X =
      450*g X.x*(81 + 75*pX X) := by
  simp only [ev, bez, cubic, features, g,pX]
  push_cast
  ring

private theorem left_eval (X : Kind) :
    ev (fun x i o => (features x i o).left) X =
      40500000*((1-X.x)/2*T X - R X*X.o - R X + 0.38*X.x + 1.25) := by
  simp only [ev, bez, cubic, features, T,R]
  push_cast
  ring

private theorem right_eval (X : Kind) :
    ev (fun x i o => (features x i o).right) X =
      40500000*(-(1+X.x)/2*T X - S X*X.i + S X - 0.24*X.x + 1.182) := by
  simp only [ev, bez, cubic, features, T,S]
  push_cast
  ring

private theorem r_eval (X : Kind) :
    ev (fun x i o => (features x i o).r) X =
      13500000*(R X + 0.24) := by
  simp only [ev, bez, cubic, features, R]
  push_cast
  ring

private theorem s_eval (X : Kind) :
    ev (fun x i o => (features x i o).s) X =
      13500000*(0.38 - S X) := by
  simp only [ev, bez, cubic, features, S]
  push_cast
  ring

private theorem down_eval (X : Kind) :
    ev (fun x i o => (features x i o).down) X =
      3*(1-X.x) := by
  simp only [ev, bez, cubic, features]
  push_cast
  ring

private theorem up_eval (X : Kind) :
    ev (fun x i o => (features x i o).up) X =
      3*(1+X.x) := by
  simp only [ev, bez, cubic, features]
  push_cast
  ring

private theorem bez_add (a b : Idx → ℝ) (t : ℝ) :
    bez (fun k => a k + b k) t = bez a t + bez b t := by
  unfold bez cubic
  ring

private theorem bez_left (a : Idx → ℝ) (b t : ℝ) :
    bez (fun k => b * a k) t = b * bez a t := by
  unfold bez cubic
  ring

private theorem bez_right (a : Idx → ℝ) (b t : ℝ) :
    bez (fun k => a k * b) t = bez a t * b := by
  unfold bez cubic
  ring

private theorem bez_const (a t : ℝ) : bez (fun _ => a) t = a := by
  unfold bez cubic
  ring

private theorem ev_add (a b : Idx → Idx → Idx → ℝ) (X : Kind) :
    ev (fun x i o => a x i o + b x i o) X = ev a X + ev b X := by
  simp only [ev, bez_add]

private theorem ev_left (a : Idx → Idx → Idx → ℝ) (b : ℝ) (X : Kind) :
    ev (fun x i o => b * a x i o) X = b * ev a X := by
  simp only [ev, bez_left]

private theorem ev_right (a : Idx → Idx → Idx → ℝ) (b : ℝ) (X : Kind) :
    ev (fun x i o => a x i o * b) X = ev a X * b := by
  simp only [ev, bez_right]

private theorem ev_const (a : ℝ) (X : Kind) : ev (fun _ _ _ => a) X = a := by
  simp only [ev, bez_const]

theorem rootD (X Y : Kind) : value root valD
    ((X.x+1)/2) ((X.i+1)/2) ((X.o+1)/2) ((Y.x+1)/2) ((Y.i+1)/2) ((Y.o+1)/2) =
    40500000 * D X Y := by
  change ev (fun x i o => ev (fun y j q => valD (root x i o y j q)) Y) X = _
  simp only [valD, root, Nat.cast_add, Nat.cast_mul, ev_add, ev_left, ev_right,
    pos_eval, neg_eval, high_eval, low_eval]
  simp only [aX, lX, pX, D]
  ring

theorem rootQ (X Y : Kind) : value root valQ
    ((X.x+1)/2) ((X.i+1)/2) ((X.o+1)/2) ((Y.x+1)/2) ((Y.i+1)/2) ((Y.o+1)/2) =
    40500000 * (Q X Y + 2) := by
  change ev (fun x i o => ev (fun y j q => valQ (root x i o y j q)) Y) X = _
  simp only [valQ, root, Nat.cast_add, Nat.cast_mul, ev_add, ev_left, ev_right,
    ev_const, left_eval, right_eval, r_eval, s_eval, up_eval, down_eval]
  unfold Q
  ring

#print axioms rootD
#print axioms rootQ

end
end Hexagon.Grid
