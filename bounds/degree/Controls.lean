import degree.Table

/-! The test must fail when the table or the claim is wrong. -/

namespace Hexagon.Degree

def second (codes : List Nat) (k : Nat) : Nat := codes.getD k 0

example : pair c28 c39 (second l28 39) = true := by decide +kernel

/-- Raise the constant term by 1/32. This asks for a coefficient below 0.5851. -/
def lowered (A B : Cell) (code : Nat) : Bool :=
  Pos.all fun i => sides fun j => Pos.all fun k => sides fun l =>
    let z := 4 * (stride code 0 * i.num + stride code 1 * pick 0 1 j +
      stride code 2 * k.num + stride code 3 * pick 0 1 l)
    let U := tail A i j
    test { U with f0 := U.f0.sub (.nat (U.h * 500000000)) } (head B k l)
      (entry code z) (entry code (z+1)) (entry code (z+2)) (entry code (z+3))

example : lowered c28 c39 (second l28 39) = false := by decide +kernel

-- The code of another pair, no code, and one flipped bit in a coefficient of T.
example : pair c28 c39 (second l28 40) = false := by decide +kernel
example : pair c28 c39 0 = false := by decide +kernel
example : pair { c28 with data := c28.data ^^^ 2 ^ 15 } c39 (second l28 39) = false := by
  decide +kernel
-- A missing pair, and a cell made wider than the table allows.
example : row c0 cells (l0.drop 1) = false := by decide +kernel
example : pair { c28 with a1 := 40, r1 := 100 } c39 (second l28 39) = false := by decide +kernel
end Hexagon.Degree
