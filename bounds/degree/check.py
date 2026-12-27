"""Exact check of the local inequality F >= 0 in degree.tex. Standard library only.

F is a quadratic form in (1, i, o, j, q) whose entries are polynomials in the
imbalances x, y and the relative degrees r, s. On each box every Bernstein
coefficient is a symmetric 5 x 5 matrix B. We check that
B + diag(-sum(l), l_1, ..., l_4) is positive definite for one of the listed
nonnegative vectors l. Then w^T B w > 0 whenever w_0 = 1 and |w_k| <= 1.
"""

import gzip
import json
import sys
from fractions import Fraction as Fr
from itertools import pairwise
from math import comb, lcm
from multiprocessing import Pool
from pathlib import Path

CUT = [Fr(33, 50), Fr(7, 5), Fr(5, 2), Fr(6)]  # classes [CUT[k], CUT[k+1]], then r >= 6
MU, DEG = Fr(11, 200), (4, 3, 4, 3)
LINEAR = 21000
ONE = {(0, 0, 0, 0): Fr(1)}


def add(*ps):
    out = {}
    for p in ps:
        for k, c in p.items():
            out[k] = out.get(k, 0) + c
    return out


def mul(*ps):
    out = ONE
    for p in ps:
        new = {}
        for a, c in out.items():
            for b, e in p.items():
                k = tuple(map(sum, zip(a, b)))
                new[k] = new.get(k, 0) + c * e
        out = new
    return out


def con(c):
    return {(0, 0, 0, 0): Fr(c)}


def lin(axis, a, b):  # a + b t on one axis
    e = [0] * 4
    e[axis] = 1
    return {(0, 0, 0, 0): Fr(a), tuple(e): Fr(b)}


def power(p, k):
    return mul(*[p] * k)


def vertex(k, ax, coef):
    """imbalance, capped degree, lower bound u for 1/degree, and the 12 multipliers"""
    x = lin(ax, -1, 2)
    if k == 3:
        r, u, basis = con(6), con(0), [power(x, a) for a in range(4)]
    else:
        lo, hi = CUT[k], CUT[k + 1]
        r = lin(ax + 1, lo, hi - lo)
        if k == 0:
            t = add(r, con(-1))
            u = add(ONE, mul(con(-1), t), power(t, 2), mul(con(-1), power(t, 3)))
            basis = [
                mul(power(x, a), power(t, b))
                for a in range(4)
                for b in range(3)
                if a + b <= 3
            ]
        else:
            z = {1: Fr(187, 100), 2: Fr(387, 100)}[k]
            u = add(con(2 / z), mul(con(-1 / z**2), r))
            t = lin(ax + 1, 0, 1)
            basis = [
                mul(power(x, a), power(t, b))
                for a in range(4)
                for b in range(2)
                if a + b <= 3
            ]
    start = [0, 9, 16, 23][k]
    size = 27
    f = [
        add({}, *[mul(con(coef[size * j + start + i]), p) for i, p in enumerate(basis)])
        for j in range(12)
    ]
    return x, r, u, f


def matrix(k, l, data):
    """entries of the symmetric matrix of F for the two degree classes"""
    v = [Fr(c, 10**6) for c in data["v"]]
    c, b, N0 = v[:3]
    coef = v[4:]
    L = Fr(10**6, 4 * 59**3)  # 1/(4 * 0.59^3)
    x, r, u, fx = vertex(k, 0, coef)
    y, s, w, fy = vertex(l, 2, coef)
    M = {(i, j): {} for i in range(5) for j in range(i, 5)}

    def put(i, j, *p):  # add p * w_i * w_j
        i, j = min(i, j), max(i, j)
        M[i, j] = add(M[i, j], mul(*p, con(1 if i == j else Fr(1, 2))))

    neg = con(-1)
    a = mul(con(Fr(1, 2)), add(con(3), mul(neg, x)))
    I = add(ONE, mul(neg, x))
    O = mul(con(Fr(1, 2)), add(ONE, x))
    J = mul(con(Fr(1, 2)), add(ONE, mul(neg, y)))
    Q = mul(con(Fr(1, 2)), add(ONE, y))
    rs = mul(r, s)
    put(0, 0, rs, a)
    for t, g in ((3, J), (4, Q)):
        put(0, t, rs, a, con(c), g)
    for t, g in ((1, I), (2, O)):
        put(0, t, rs, con(c), g)
        for z, h in ((3, J), (4, Q)):
            put(t, z, rs, con(-b), g, h)
    slope = -2 * L * (c - b * MU)
    for z, d in ((x, u), (y, w)):
        put(0, 0, con(Fr(1, 2)), d, add(con(N0), mul(con(slope), z)))
    put(0, 0, con(-N0 - L * (1 + b * MU**2)))
    quad = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
    far = [0, 3, 4]
    for (g, h), p, q in zip(quad, fx, fy):
        put(g, h, add(ONE, mul(neg, x)), p)
        put(far[g], far[h], mul(neg, add(ONE, y)), q)
    for t in range(3):
        put(0, t, y, fx[6 + t])
        put(2, t, neg, fx[6 + t])
        put(0, far[t], x, fy[9 + t])
        put(3, far[t], neg, fy[9 + t])
    return M


def bernstein(p):
    """flat list of coefficients in the tensor Bernstein basis"""
    A = {k: c for k, c in p.items() if c}
    assert all(e <= d for k in A for e, d in zip(k, DEG))
    for ax, d in enumerate(DEG):
        B = {}
        for k, c in A.items():
            for i in range(k[ax], d + 1):
                n = k[:ax] + (i,) + k[ax + 1 :]
                B[n] = B.get(n, 0) + c * Fr(comb(i, k[ax]), comb(d, k[ax]))
        A = B
    return [
        A.get((a, b, c, d), Fr(0))
        for a in range(5)
        for b in range(4)
        for c in range(5)
        for d in range(4)
    ]


STR = (80, 20, 4, 1)


def half(row, ax, side):
    """de Casteljau step, scaled by 2^DEG[ax]"""
    d, st = DEG[ax], STR[ax]
    out = [0] * 400
    for base in range(400):
        if (base // st) % (d + 1):
            continue
        c = [row[base + st * i] for i in range(d + 1)]
        if side:
            c.reverse()
        res = []
        for i in range(d + 1):
            res.append(c[0] << (d - i))
            c = [p + q for p, q in pairwise(c)]
        if side:
            res.reverse()
        out[base : base + st * (d + 1) : st] = res
    return out


def positive(m):
    """Sylvester's criterion by fraction-free elimination"""
    m = [list(r) for r in m]
    prev = 1
    for k in range(5):
        p = m[k][k]
        if p <= 0:
            return False
        for i in range(k + 1, 5):
            for j in range(i, 5):
                m[i][j] = (m[i][j] * p - m[k][i] * m[k][j]) // prev
        prev = p
    return True


KEYS = [(i, j) for i in range(5) for j in range(i, 5)]


def leaf(rows, scale, lams):
    shifts = [[-sum(l) * scale] + [z * scale for z in l] for l in lams]
    last = 0
    for e in zip(*rows):
        m = [[0] * 5 for _ in range(5)]
        for (i, j), c in zip(KEYS, e):
            m[i][j] = m[j][i] = c
        for t in [last] + [t for t in range(len(lams)) if t != last]:
            a = [r[:] for r in m]
            for i in range(5):
                a[i][i] += shifts[t][i]
            if positive(a):
                last = t
                break
        else:
            return False
    return True


def run(job):
    """walk the binary tree; the leaves must cover the cube exactly"""
    k, l, prefix, data = job
    M = matrix(k, l, data)
    rows = [bernstein(M[z]) for z in KEYS]
    den = lcm(65536, *[c.denominator for r in rows for c in r])
    rows = [[int(c * den) for c in r] for r in rows]
    scale = den // 65536
    leaves = {h: ls for h, ls in data["boxes"][f"{k}{l}"] if h.startswith(prefix)}
    assert all(z >= 0 for ls in leaves.values() for lam in ls for z in lam)
    inner = {h[:i] for h in leaves for i in range(len(prefix), len(h), 2)}
    axis = {}
    for h in leaves:
        for i in range(len(prefix), len(h), 2):
            assert axis.setdefault(h[:i], h[i]) == h[i]
    for i in range(0, len(prefix), 2):
        ax = int(prefix[i])
        rows = [half(r, ax, int(prefix[i + 1])) for r in rows]
        scale <<= DEG[ax]
    count, stack = 0, [(prefix, rows, scale)]
    while stack:
        h, rows, scale = stack.pop()
        if h in leaves:
            assert h not in inner
            if not leaf(rows, scale, leaves[h]):
                raise SystemExit(f"failed box {k}{l}:{h}")
            count += 1
            continue
        assert h in inner, f"missing box {k}{l}:{h}"
        ax = int(axis[h])
        for side in (0, 1):
            stack.append(
                (f"{h}{ax}{side}", [half(r, ax, side) for r in rows], scale << DEG[ax])
            )
    assert count == len(leaves)
    return count


def main():
    path = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).with_name("certificate.json.gz")
    )
    data = json.loads(gzip.decompress(path.read_bytes()))
    c, b, N0 = [Fr(z, 10**6) for z in data["v"][:3]]
    L = Fr(10**6, 4 * 59**3)
    eta = 1 - 2 * c - b
    # H lies in (0, 3/2], N is nonnegative, and the linear term stays below LINEAR
    assert b > 0 and c > 0 and eta > 0 and 1 + max(b, 2 * c - b) <= Fr(3, 2)
    assert N0 >= 2 * L * abs(c - b * MU) and 720 / (eta * L) < LINEAR
    jobs = []
    for k in range(4):
        for l in range(4):
            tree = [h for h, _ in data["boxes"][f"{k}{l}"]]
            todo = [""]
            while todo:  # share large trees between processes
                p = todo.pop()
                sub = [h for h in tree if h.startswith(p)]
                if len(sub) > 150 and len(p) < 40:
                    ax = {h[len(p)] for h in sub}
                    assert len(ax) == 1
                    ax = ax.pop()
                    todo += [p + ax + "0", p + ax + "1"]
                else:
                    jobs.append((k, l, p, data))
    with Pool() as pool:
        total = sum(pool.imap_unordered(run, jobs))
    assert total == sum(map(len, data["boxes"].values()))
    print(f"{total} boxes verified exactly")


if __name__ == "__main__":
    main()
