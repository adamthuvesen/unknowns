"""Exact verification of the six-variable inequality. Python 3, no dependencies."""

from fractions import Fraction
from itertools import product

# Cubic Bernstein coefficients of 1, t, t^2, t^3 on [-1,1], multiplied by 3.
M = ((3, 3, 3, 3), (-3, -1, 1, 3), (3, -1, -1, 3), (-3, 3, -3, 3))
WEIGHTS = (
    (10350, 21316, 28356, 428, 1024, -11825, 3360, -16593, 1345, 7690),
    (11602, 1054, 1276, 12843, -7741, -1304, -557, 1, -46, -10675),
    (-16902, 12380, 26205, 5231, 10357, 2039, 5231, -7352, 0, 0),
)
BASIS = (
    (0, 0, 0),
    (1, 0, 0),
    (0, 1, 0),
    (0, 0, 1),
    (2, 0, 0),
    (1, 1, 0),
    (1, 0, 1),
    (0, 2, 0),
    (0, 1, 1),
    (0, 0, 2),
)
SCALE = 40500000


def vertex(index):
    """Apply one tensor coefficient functional to the polynomials of one type."""

    def moment(p, q=0, r=0):
        return Fraction(M[p][index[0]] * M[q][index[1]] * M[r][index[2]], 27)

    def form(row, a=0, b=0, c=0):
        return (
            sum(w * moment(p + a, q + b, r + c) for w, (p, q, r) in zip(row, BASIS))
            / 100000
        )

    def g(p, q=0, r=0):
        return moment(p, q, r) - Fraction(19, 100) * moment(p + 1, q, r)

    incoming = (g(0, 1) - g(1, 1)) / 2
    outgoing = (g(0, 0, 1) + g(1, 0, 1)) / 2
    T, R, S = WEIGHTS
    return (
        moment(1),
        g(0),
        (3 * g(0) - g(1)) / 2,
        2 * incoming + outgoing,
        incoming + outgoing,
        (form(T) - form(T, 1)) / 2,
        (form(T) + form(T, 1)) / 2,
        form(R),
        form(R, 0, 0, 1),
        form(S),
        form(S, 0, 1),
    )


def initial(threshold):
    vertices = [vertex(i) for i in product(range(4), repeat=3)]

    def scaled(value):
        result = value * SCALE
        if result.denominator != 1:
            raise ArithmeticError("nonintegral coefficient")
        return result.numerator

    D, Q = [], []
    for left, right in product(vertices, repeat=2):
        x, _, ga, gl, _, tx, _, r, ro, _, _ = left
        y, gy, _, _, gp, _, ty, _, _, s, sj = right
        D.append(scaled(ga * (gy + 19 * gp / 100) + gl * (19 * gy - 56 * gp) / 100))
        Q.append(scaled(threshold + tx - ty + y * r - ro + x * s - sj))
    return D, Q


def split(values, stride):
    """Midpoint de Casteljau subdivision, scale both child arrays by 8."""
    left, right = [0] * 4096, [0] * 4096
    for start in range(0, 4096, 4 * stride):
        for i in range(start, start + stride):
            j, k, l = i + stride, i + 2 * stride, i + 3 * stride
            a, b, c, d = values[i], values[j], values[k], values[l]
            left[i], left[j], left[k] = 8 * a, 4 * (a + b), 2 * (a + 2 * b + c)
            left[l] = right[i] = a + 3 * (b + c) + d
            right[j], right[k], right[l] = 2 * (b + 2 * c + d), 4 * (c + d), 8 * d
    return left, right


def certify(D, Q, denom, depth=0):
    square = denom**2
    for i, (a, b) in enumerate(zip(D, Q, strict=True)):
        if a * square < max(b, 0) ** 3:
            break
    else:
        return 1, depth

    # Bisect a coordinate where this unresolved coefficient is interior.
    candidates = []
    for stride in (1, 4, 16, 64, 256, 1024):
        if (i // stride) % 4 in (1, 2):
            curvature = sum(
                abs(v[i - stride] + v[i + stride] - 2 * v[i]) for v in (D, Q)
            )
            candidates.append((curvature, stride))
    if not candidates or depth >= 48:
        raise ValueError(f"unverified box at depth {depth}, coefficient {i}")
    stride = max(candidates)[1]
    d0, d1 = split(D, stride)
    q0, q1 = split(Q, stride)
    n0, h0 = certify(d0, q0, 8 * denom, depth + 1)
    n1, h1 = certify(d1, q1, 8 * denom, depth + 1)
    return 1 + n0 + n1, max(h0, h1)


if __name__ == "__main__":
    nodes, depth = certify(*initial(Fraction(1052, 1000)), SCALE)
    if 2 * 10**27 >= (2 * 598822 * 1052) ** 3:
        raise ArithmeticError("rounding failed")
    print("verified", nodes, "boxes, maximum depth", depth)
