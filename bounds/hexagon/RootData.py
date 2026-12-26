"""Generate the nonnegative factorization used to initialize the Lean grid."""

from fractions import Fraction
from itertools import product

from certificate import SCALE, initial, vertex


def scaled(n):
    if n < 0 or n.denominator != 1:
        raise ArithmeticError(n)
    return int(n)


def row(index):
    x, g, a, l, p, t, u, r, ro, s, sj = vertex(index)
    return tuple(
        scaled(n)
        for n in (
            450 * (a + l),
            450 * (a - l),
            450 * (119 * g - 37 * p),
            450 * (81 * g + 75 * p),
            SCALE * (t - ro - r + Fraction(38, 100) * x + Fraction(125, 100)),
            SCALE * (-u - sj + s - Fraction(24, 100) * x + Fraction(1182, 1000)),
            13500000 * (r + Fraction(24, 100)),
            13500000 * (Fraction(38, 100) - s),
            3 * (1 - x),
            3 * (1 + x),
        )
    )


def main():
    rows = {index: row(index) for index in product(range(4), repeat=3)}
    d, q = initial(Fraction(1052, 1000))
    for k, (l, r) in enumerate(product(rows.values(), repeat=2)):
        if l[0] * r[2] + l[1] * r[3] != d[k]:
            raise ArithmeticError(k)
        if l[4] + r[5] + l[6] * r[9] + l[8] * r[7] != q[k] + 2 * SCALE:
            raise ArithmeticError(k)
    print("""import hexagon.Grid

/-! Initial Bernstein coefficients. The small table comes from RootData.py.
The real polynomial identities for the table are proved in Root.lean. -/

namespace Hexagon.Grid

structure Features where
  pos : Nat
  neg : Nat
  high : Nat
  low : Nat
  left : Nat
  right : Nat
  r : Nat
  s : Nat
  down : Nat
  up : Nat

def features : Idx → Idx → Idx → Features""")
    for index, values in rows.items():
        lhs = ", ".join("." + "abcd"[i] for i in index)
        rhs = ", ".join(map(str, values))
        print(f"  | {lhs} => ⟨{rhs}⟩")
    print("""
def root : Grid := fun x i o y j q =>
  let a := features x i o
  let b := features y j q
  ⟨a.pos * b.high + a.neg * b.low,
   a.left + b.right + a.r * b.up + a.down * b.s⟩

end Hexagon.Grid""")


if __name__ == "__main__":
    main()
