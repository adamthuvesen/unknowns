import degree.Exact
import degree.Sums

/-! The multipliers are given on cells of the (imbalance, degree) plane. On a
pair of cells the local inequality is a quadratic form in 1, i, o, j, q. Its
entries have degree two in each imbalance and one in each degree. We check the
form at the 6 x 6 pairs of Bernstein control points. -/

noncomputable section
namespace Hexagon.Degree
set_option maxHeartbeats 4000000

inductive Pos where
  | lo | mid | hi

def Pos.num : Pos → Nat
  | .lo => 0 | .mid => 1 | .hi => 2

def Pos.all (f : Pos → Bool) : Bool := f .lo && (f .mid && f .hi)
def sides (f : Bool → Bool) : Bool := f false && f true

/-- The imbalance runs from a0/20-1 to a1/20-1 and the capped degree from
r0/100 to r1/100. The bound for the inverse degree is linear, from k0 to k1 in
units of 1/100000. The coefficients of T, R and S are 20 bits each. -/
structure Cell where
  a0 : Nat
  a1 : Nat
  r0 : Nat
  r1 : Nat
  k0 : Nat
  k1 : Nat
  data : Nat

def Cell.field (C : Cell) (k : Nat) : Z :=
  ⟨Nat.mod (Nat.shiftRight C.data (Nat.mul 20 k)) 1048576, 524288⟩

def pick (a b : Nat) : Bool → Nat
  | false => a | true => b

/-- Corner values of the six coefficients of T. -/
def Cell.t (C : Cell) (f : Nat) (i j : Bool) : Z :=
  C.field (Nat.add (Nat.mul 4 f) (Nat.add (pick 0 1 i) (pick 0 2 j)))
/-- Control values of R for f = 0, 1, 2 and of S for f = 3, 4, 5. -/
def Cell.s (C : Cell) (f : Nat) (i : Pos) (j : Bool) : Z :=
  C.field (Nat.add (Nat.add 24 (Nat.mul 6 f)) (Nat.add i.num (pick 0 3 j)))

/-- Bernstein controls of a linear function, and of a product of two. The
middle one is doubled. -/
def line (a b : Nat) : Pos → Nat
  | .lo => a | .mid => Nat.add a b | .hi => b
def prod (a b : Nat) (p q : Z) : Pos → Z
  | .lo => p.scale a | .mid => (q.scale a).add (p.scale b) | .hi => q.scale b

/-- One end of an edge at a control point. The common scale is 1.6e10. -/
structure Side where
  h : Nat
  x : Z
  u : Nat
  v : Nat
  w : Nat
  f0 : Z
  f1 : Z
  f2 : Z
  f3 : Z
  f4 : Z
  f5 : Z
  g0 : Z
  g1 : Z
  g2 : Z

def Cell.inv (C : Cell) (i : Pos) (j : Bool) : Z :=
  .nat (Nat.mul (Nat.mul 8 (pick C.k0 C.k1 j))
    (line (Nat.sub 30804 (Nat.mul 300 C.a0)) (Nat.sub 30804 (Nat.mul 300 C.a1)) i))

def Cell.down (C : Cell) (f : Nat) (i : Pos) (j : Bool) : Z :=
  (prod (Nat.sub 40 C.a0) (Nat.sub 40 C.a1) (C.t f false j) (C.t f true j) i).scale 8000
def Cell.up (C : Cell) (f : Nat) (i : Pos) (j : Bool) : Z :=
  (prod C.a0 C.a1 (C.t f false j) (C.t f true j) i).scale 8000

def tail (C : Cell) (i : Pos) (j : Bool) : Side where
  h := line 1 1 i
  x := .diff (line C.a0 C.a1 i) (line 20 20 i)
  u := Nat.mul (pick C.r0 C.r1 j) (line (Nat.sub 80 C.a0) (Nat.sub 80 C.a1) i)
  v := Nat.mul (Nat.mul 2 (pick C.r0 C.r1 j)) (line (Nat.sub 40 C.a0) (Nat.sub 40 C.a1) i)
  w := Nat.mul (pick C.r0 C.r1 j) (line C.a0 C.a1 i)
  f0 := (((C.down 0 i j).add (C.inv i j)).sub (.nat (line 59188800000 59188800000 i))).norm
  f1 := (C.down 1 i j).norm
  f2 := ((C.down 2 i j).sub ((C.s 0 i j).scale 160000)).norm
  f3 := (C.down 3 i j).norm
  f4 := ((C.down 4 i j).sub ((C.s 1 i j).scale 160000)).norm
  f5 := ((C.down 5 i j).sub ((C.s 2 i j).scale 160000)).norm
  g0 := ((C.s 0 i j).scale 8000).norm
  g1 := ((C.s 1 i j).scale 8000).norm
  g2 := ((C.s 2 i j).scale 8000).norm

def head (C : Cell) (i : Pos) (j : Bool) : Side where
  h := line 1 1 i
  x := .diff (line C.a0 C.a1 i) (line 20 20 i)
  u := Nat.mul (pick C.r0 C.r1 j) (line 40 40 i)
  v := Nat.mul (pick C.r0 C.r1 j) (line (Nat.sub 40 C.a0) (Nat.sub 40 C.a1) i)
  w := Nat.mul (pick C.r0 C.r1 j) (line C.a0 C.a1 i)
  f0 := ((C.inv i j).sub (C.up 0 i j)).norm
  f1 := ((Z.nat 0).sub ((C.up 1 i j).add ((C.s 3 i j).scale 160000))).norm
  f2 := ((Z.nat 0).sub (C.up 2 i j)).norm
  f3 := ((Z.nat 0).sub ((C.up 3 i j).add ((C.s 4 i j).scale 160000))).norm
  f4 := ((Z.nat 0).sub ((C.up 4 i j).add ((C.s 5 i j).scale 160000))).norm
  f5 := ((Z.nat 0).sub (C.up 5 i j)).norm
  g0 := ((C.s 3 i j).scale 8000).norm
  g1 := ((C.s 4 i j).scale 8000).norm
  g2 := ((C.s 5 i j).scale 8000).norm

/-- Twice the form plus the sum of l (w^2 - 1) is positive definite. -/
def test (U V : Side) (l1 l2 l3 l4 : Nat) : Bool :=
  let hh := Nat.mul 7812500 (Nat.mul U.h V.h)
  pos5
    (((((Z.nat (Nat.mul 1000 (Nat.mul U.u V.u))).add
      ((U.f0.scale V.h).add (V.f0.scale U.h))).add
      ((V.x.mul U.g0).add (U.x.mul V.g0))).scale 2).sub
      (.nat (Nat.mul hh (Nat.add (Nat.add l1 l2) (Nat.add l3 l4))))).norm
    (((Z.nat (Nat.mul 270 (Nat.mul U.v V.u))).add (U.f1.scale V.h)).add (V.x.mul U.g1)).norm
    (((Z.nat (Nat.mul 270 (Nat.mul U.w V.u))).add (U.f2.scale V.h)).add (V.x.mul U.g2)).norm
    (((Z.nat (Nat.mul 270 (Nat.mul U.u V.v))).add (V.f1.scale U.h)).add (U.x.mul V.g1)).norm
    (((Z.nat (Nat.mul 270 (Nat.mul U.u V.w))).add (V.f2.scale U.h)).add (U.x.mul V.g2)).norm
    ((U.f3.scale (Nat.mul 2 V.h)).add (.nat (Nat.mul hh l1))).norm
    (U.f4.scale V.h)
    (.diff 0 (Nat.mul 431 (Nat.mul U.v V.v)))
    (.diff 0 (Nat.mul 431 (Nat.mul U.v V.w)))
    ((U.f5.scale (Nat.mul 2 V.h)).add (.nat (Nat.mul hh l2))).norm
    (.diff 0 (Nat.mul 431 (Nat.mul U.w V.v)))
    (.diff 0 (Nat.mul 431 (Nat.mul U.w V.w)))
    ((V.f3.scale (Nat.mul 2 U.h)).add (.nat (Nat.mul hh l3))).norm
    (V.f4.scale U.h)
    ((V.f5.scale (Nat.mul 2 U.h)).add (.nat (Nat.mul hh l4))).norm

/-- The code of a pair starts with four strides and a width. Control points
with the same index share their four numbers l. -/
def entry (code k : Nat) : Nat :=
  let w := Nat.mod (Nat.shiftRight code 24) 32
  Nat.mod (Nat.shiftRight code (Nat.add 29 (Nat.mul w k))) (Nat.pow 2 w)
def stride (code k : Nat) : Nat := Nat.mod (Nat.shiftRight code (Nat.mul 6 k)) 64

def pair (A B : Cell) (code : Nat) : Bool :=
  Pos.all fun i => sides fun j => Pos.all fun k => sides fun l =>
    let z := Nat.mul 4 (Nat.add
      (Nat.add (Nat.mul (stride code 0) i.num) (Nat.mul (stride code 1) (pick 0 1 j)))
      (Nat.add (Nat.mul (stride code 2) k.num) (Nat.mul (stride code 3) (pick 0 1 l))))
    test (tail A i j) (head B k l) (entry code z) (entry code (Nat.add z 1))
      (entry code (Nat.add z 2)) (entry code (Nat.add z 3))

def row (A : Cell) : List Cell → List Nat → Bool
  | [], [] => true
  | B :: Bs, code :: codes => pair A B code && row A Bs codes
  | _, _ => false
end Hexagon.Degree
