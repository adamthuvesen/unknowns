"""Exact check of the pattern in the last section of degree.tex. Standard library only."""

from fractions import Fraction as Fr
from itertools import product

SHARE = [Fr(2875, 10**4), Fr(1500, 10**4), Fr(3425, 10**4), Fr(2200, 10**4)]
ARROWS = {
    (0, 1): 1965,
    (0, 2): 18657,
    (0, 3): 9043,
    (1, 2): 9744,
    (1, 3): 4746,
    (3, 2): 14209,
}


def main() -> None:
    mass = {k: Fr(v, 10**5) for k, v in ARROWS.items()}
    m = lambda a, b: mass.get((a, b), Fr(0))
    load: dict[tuple[int, int], Fr] = {}
    # u - x -> y - v, where the first edge counts twice if it points to x
    for u, x, y, v in product(range(4), repeat=4):
        first = (2 * m(u, x) + m(x, u)) / SHARE[x]
        last = (m(y, v) + m(v, y)) / SHARE[y]
        key = (min(u, v), max(u, v))
        load[key] = load.get(key, Fr(0)) + first * m(x, y) * last
    assert sum(SHARE) == 1
    for (a, b), w in load.items():
        room = SHARE[a] ** 2 if a == b else 2 * SHARE[a] * SHARE[b]
        assert w <= room, (a, b)
    print(
        "every pair of classes within capacity; edge coefficient",
        float(sum(mass.values())),
    )


if __name__ == "__main__":
    main()
