import hexagon.Cache
import hexagon.RootData

namespace Hexagon.Grid

inductive Plan where
  | stop
  | split (axis : Axis) (lo hi : Plan)

def Plan.run : Plan → Grid → Nat → Bool
  | .stop, p, w => passes p w
  | .split axis lo hi, p, w =>
    lo.run (table (cut false axis p)).get (8*w) &&
    hi.run (table (cut true axis p)).get (8*w)

/-- A split plan is only a search hint. Every plan has to check all of its leaves. -/
def decode (s : String) : Option Plan :=
  let step (c : Char) (stack : Option (List Plan)) := do
    let stack ← stack
    if c == '6' then return Plan.stop :: stack
    let lo :: hi :: more := stack | none
    let axis ← match c with
      | '0' => some Axis.x
      | '1' => some Axis.i
      | '2' => some Axis.o
      | '3' => some Axis.y
      | '4' => some Axis.j
      | '5' => some Axis.q
      | _ => none
    return Plan.split axis lo hi :: more
  match s.toList.foldr step (some []) with
  | some [p] => some p
  | _ => none

def audit (s : String) := match decode s with
  | none => false
  | some t => t.run (table root).get 40500000

def planText := (include_str "plan.txt").trimAscii.toString
end Hexagon.Grid
