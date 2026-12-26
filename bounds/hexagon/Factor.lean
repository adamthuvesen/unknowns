import hexagon.Replay

namespace Hexagon.Grid.Factor
open Idx

/-- Each side depends on three of the six coordinates. The final field
is the homogeneous coordinate, initially one. -/
structure Row where
  p : Nat
  n : Nat
  u : Nat
  v : Nat
  t : Nat
  h : Nat

def pair (l r : Row) : Cell :=
  ⟨l.p*r.p + l.n*r.n, l.u*r.h + l.h*r.u + l.v*r.v + l.t*r.t⟩

abbrev Side := Idx → Idx → Idx → Row

structure Box where
  l : Side
  r : Side
  w : Nat

def start : Box :=
  ⟨fun x i o => let f := features x i o; ⟨f.pos, f.neg, f.left, f.r, f.down, 1⟩,
   fun y j q => let f := features y j q; ⟨f.high, f.low, f.right, f.up, f.s, 1⟩,
   40500000⟩

def mix (s : Bool) (k : Idx) (f : Idx → Row) : Row :=
  let m (g : Row → Nat) := blend s k (g (f a)) (g (f b)) (g (f c)) (g (f d))
  ⟨m Row.p, m Row.n, m Row.u, m Row.v, m Row.t, m Row.h⟩

def child (p : Box) (axis : Axis) (s : Bool) : Box :=
  match axis with
  | .x => ⟨fun x i o => mix s x (fun z => p.l z i o), p.r, 8*p.w⟩
  | .i => ⟨fun x i o => mix s i (fun z => p.l x z o), p.r, 8*p.w⟩
  | .o => ⟨fun x i o => mix s o (fun z => p.l x i z), p.r, 8*p.w⟩
  | .y => ⟨p.l, fun y j q => mix s y (fun z => p.r z j q), 8*p.w⟩
  | .j => ⟨p.l, fun y j q => mix s j (fun z => p.r y z q), 8*p.w⟩
  | .q => ⟨p.l, fun y j q => mix s q (fun z => p.r y j z), 8*p.w⟩

def test (w : Nat) (l r : Row) :=
  let c := pair l r
  let v := c.q - 2*w
  Nat.ble (v*v*v) (c.d*(w*w))

def run : Plan → Box → Bool
  | .stop, p =>
    all4 fun x => all4 fun i => all4 fun o => all4 fun y => all4 fun j => all4 fun q =>
      test p.w (p.l x i o) (p.r y j q)
  | .split axis lo hi, p =>
    run lo (child p axis false) && run hi (child p axis true)

def Checked (p : Box) : Prop := ∃ t, run t p = true

theorem fork (p : Box) (axis : Axis) (lo : Checked (child p axis false))
    (hi : Checked (child p axis true)) : Checked p := by
  obtain ⟨l,hl⟩ := lo
  obtain ⟨r,hr⟩ := hi
  exact ⟨.split axis l r, by rw [run, hl, hr]; rfl⟩

end Hexagon.Grid.Factor
