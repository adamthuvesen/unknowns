import hexagon.Grid

namespace Hexagon.Grid
open Idx
inductive Axis where
  | x | i | o | y | j | q
  deriving Repr

def cut (r : Bool) (axis : Axis) (p : Grid) : Grid :=
  match axis with
  | .x => fun x i o y j q => branch r x (fun z => p z i o y j q)
  | .i => fun x i o y j q => branch r i (fun z => p x z o y j q)
  | .o => fun x i o y j q => branch r o (fun z => p x i z y j q)
  | .y => fun x i o y j q => branch r y (fun z => p x i o z j q)
  | .j => fun x i o y j q => branch r j (fun z => p x i o y z q)
  | .q => fun x i o y j q => branch r q (fun z => p x i o y j z)

def all4 (f : Idx → Bool) : Bool := f a && f b && f c && f d

def passes (p : Grid) (w : Nat) : Bool :=
  all4 fun x => all4 fun i => all4 fun o => all4 fun y => all4 fun j => all4 fun q =>
    (p x i o y j q).good w
