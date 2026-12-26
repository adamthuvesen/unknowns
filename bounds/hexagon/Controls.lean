import hexagon.Replay

open Hexagon.Grid

/-- Raise 1.052 to 1.100. The affected corner already fails before subdivision. -/
def inflated : Grid := fun x i o y j q =>
  let p := root x i o y j q
  { p with q := p.q + 1944000 }

example : (inflated .a .d .a .a .d .a).good 40500000 = false := by decide +kernel

/-- Prune the left subtree while keeping a well-formed tree. -/
def main : IO Unit := do
  let some (.split axis lo hi) := decode planText | throw (IO.userError "invalid tree")
  let short := Plan.split axis .stop hi
  if short.run (table root).get 40500000 then throw (IO.userError "accepted shortened tree")
  if audit "6" || audit "06" || audit "66" then throw (IO.userError "accepted bad input")
  if (Plan.split axis lo hi).run (table inflated).get 40500000 then
    throw (IO.userError "accepted false bound")
  IO.println "Rejected the pruned tree, malformed inputs and the false constant 1.100."
