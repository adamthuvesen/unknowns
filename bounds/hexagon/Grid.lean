import hexagon.Bernstein

namespace Hexagon.Grid
inductive Idx where
  | a | b | c | d
  deriving DecidableEq, Repr
open Idx

structure Cell where
  d : Nat
  q : Nat
  deriving Repr

-- The two stored nonnegative integers represent D and Q+2 times a common denominator.
def Cell.good (w : Nat) (p : Cell) : Bool :=
  let v := p.q - 2*w
  decide (v*v*v ≤ p.d*w*w)

def blend (right : Bool) (k : Idx) (a b c d : Nat) : Nat :=
  match right, k with
  | false, .a => 8*a
  | false, .b => 4*(a+b)
  | false, .c => 2*(a+2*b+c)
  | false, .d | true, .a => a+3*(b+c)+d
  | true, .b => 2*(b+2*c+d)
  | true, .c => 4*(c+d)
  | true, .d => 8*d

def branch (right : Bool) (k : Idx) (p : Idx → Cell) : Cell :=
  ⟨blend right k (p a).d (p b).d (p c).d (p d).d,
   blend right k (p a).q (p b).q (p c).q (p d).q⟩

noncomputable def bez (f : Idx → ℝ) (t : ℝ) := cubic (f a) (f b) (f c) (f d) t

set_option linter.dupNamespace false in
abbrev Grid := Idx → Idx → Idx → Idx → Idx → Idx → Cell

noncomputable def value (p : Grid) (f : Cell → ℝ) (x i o y j q : ℝ) :=
  bez (fun X => bez (fun I => bez (fun O => bez (fun Y => bez (fun J =>
    bez (fun Q => f (p X I O Y J Q)) q) j) y) o) i) x

noncomputable def valD (p : Cell) : ℝ := p.d
noncomputable def valQ (p : Cell) : ℝ := p.q
end Hexagon.Grid
