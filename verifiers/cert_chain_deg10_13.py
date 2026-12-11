#!/usr/bin/env python3
"""Exact rational certification (zero floats, zero bare asserts) of 4 additional
non-solvable primitive groups via R3-Slot A's without-replacement stabilizer-chain
budget + finite-dimensional radial tilted Gaussian bound + exact motion bound +
overlay list-size bound (E = 1):
  - (13, 7) PSL(3, 3)         [order 5,616, chain (13, 12, 9, 4), d=8, K=96, E=1]
  - (10, 4) PGL(2, 9) = A6:C2 [order   720, chain (10,  9, 8),    d=8, K=48, E=1]
  - (10, 6) M(10)     = A6.C2 [order   720, chain (10,  9, 8),    d=8, K=48, E=1]
  - (10, 3) A_6               [order   360, index-2 subgroup of PGL(2,9)]
"""
import ast
from bisect import bisect_left
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import isqrt, prod
from pathlib import Path


def need(ok, msg="certificate failed"):
    if not ok:
        raise ArithmeticError(str(msg))


# Outward-rounded natural logs on [1, 2] at grid N = 32768 in units of U = 2^40
N = 32768
U = 1 << 40
LOW, HIGH = [0], [0]
for _j in range(N, 2 * N):
    LOW.append(LOW[-1] + U // (_j + 1))
    HIGH.append(HIGH[-1] + (U + _j - 1) // _j)
L2, H2 = LOW[-1], HIGH[-1]


def logs(x):
    x = F(x)
    a, b = x.numerator, x.denominator
    need(a > 0, "log domain")
    k = a.bit_length() - b.bit_length()
    if k >= 0:
        b <<= k
    else:
        a <<= -k
    if a < b:
        k -= 1
        a *= 2
    i, rem = divmod((a - b) * N, b)
    return (
        LOW[i] + k * (L2 if k >= 0 else H2),
        HIGH[i + bool(rem)] + k * (H2 if k >= 0 else L2),
    )


def ceil_f(x: F) -> int:
    return -((-x.numerator) // x.denominator)


def eu(x):
    a = ceil_f(F(x))
    k = a // L2

    def base(i):
        return i * (L2 if i >= 0 else H2)

    while base(k) + L2 < a:
        k += 1
    i = bisect_left(LOW, a - base(k))
    return F(N + i, N) * (F(2) ** k)


def pu(x: F, a: int, b: int) -> F:
    if not x:
        return F(0)
    return eu(F(logs(x)[1] * a, b))


def motion(p: F, m: int) -> F:
    y = pu(p, 2, m) - 1
    return min(F(1), pu(max(y, F(0)), m, 2))


def radial(n: int) -> F:
    return (
        F(sum(logs(j)[0] for j in range(n, 2 * n)), n)
        - U * sum((F(1, j) for j in range(1, n)), F(0))
        - 2 * H2
    )


def ff(d, const):
    x = (1 + 1 / F(d)) * logs(1 + F(d))[0] + const
    return x.numerator // x.denominator


@lru_cache(None)
def cyc_R(l: int) -> int:
    if l == 1:
        return 1
    if l == 3:
        return 6
    if l == 4:
        return 12
    best = 1
    for j in range(l // 2 + 1):
        for t in range((l - 2 * j) // 3 + 1):
            for u in range((l - 2 * j - 3 * t) // 3 + 1):
                if j + 2 * t + 4 * u <= l:
                    best = max(best, (2 ** j) * (4 ** t) * (6 ** u))
    return best


def overlay2(g, h):
    n = len(g)
    seen = set()
    R = 1
    for i in range(n):
        if i in seen:
            continue
        stack = [i]
        S = {i}
        while stack:
            a = stack.pop()
            for b in (g[a], h[a]):
                if b not in S:
                    S.add(b)
                    stack.append(b)
        seen.update(S)
        v = len(S)
        if v == 1:
            continue
        if v == 2:
            R *= 4
        elif any(g[x] == x or h[x] == x for x in S):
            R *= 24 if v == 4 else 4 ** (2 * v // 3)
        else:
            R *= cyc_R(v) ** 2
    return R


def stats(g):
    n = len(g)
    seen = 0
    ls = []
    for i in range(n):
        if (seen >> i) & 1:
            continue
        j = i
        m = 0
        while not ((seen >> j) & 1):
            seen |= 1 << j
            j = g[j]
            m += 1
        if m > 1:
            ls.append(m)
    return ls


def allperms(n, gens_1based):
    eye = bytes(range(n))
    gens = [[x - 1 for x in g] for g in gens_1based]
    tables = [bytes(g) + bytes(range(n, 256)) for g in gens]
    seen = {eye}
    todo = [eye]
    for g in todo:
        for tab in tables:
            h = g.translate(tab)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return todo


def build_table(n: int, chain, z: F):
    k = len(chain)
    alpha = [F(s - 1, n - 1) for s in chain]
    const = radial(n)
    slopes = range(49)
    fix = [None] * len(slopes)
    mov = [None] * len(slopes)
    W = 160
    for b in range(W, n * W):
        fv = ff(F(b, W), const)
        d = F(b + 1, W)
        x = d - 1 + z
        hf = sum(logs(a * x + (1 - a) * z)[1] for a in alpha)
        hm = sum(logs(a * x + (1 - a) * F(1))[1] for a in alpha)
        for i in slopes:
            yf = 2 * hf - i * fv
            ym = 2 * hm - i * fv
            if fix[i] is None or fix[i] < yf:
                fix[i] = yf
            if mov[i] is None or mov[i] < ym:
                mov[i] = ym
    return (n, k, z, fix, mov)


def budget(table, lp: int, m: int) -> F:
    n, k, z, fx, mv = table
    fm = n - m
    bias = -2 * k * fm * logs(z)[0]
    best = min(i * lp + fm * fx[i] + m * mv[i] for i in range(len(fx)))
    return eu(F(best + bias, 2 * n))


def certify_analytic(n: int, chain, order: int, motions, K: int, D0: int):
    k = len(chain)
    d_min = min(motions)
    h = d_min // 2
    need(2 * h == d_min, "even d_min")
    # Small-P cutoff (1, 17/16]: order * (1/16)^(h - 1) < h^h
    need(order * (F(1, 16) ** (h - 1)) < F(h ** h), ("small-P", n, order))
    # Large-P cutoff P >= D0^k: n * f_n(D0) >= k * log(D0) and slope >= k/n
    const = radial(n)
    need(n * ff(D0, const) >= k * logs(D0)[1], ("large-P val", n, D0))
    need(n * (D0 * U - logs(D0 + 1)[1]) >= D0 * k * U, ("large-P slope", n, D0))

    tabs = [build_table(n, chain, F(1, 2)), build_table(n, chain, F(1))]
    a_num, a_den = n - 2 * k, n
    lo = F(17, 16)
    lim = F(D0 ** k)
    while lo < lim:
        p = lo + F(max(1, (lo * 256).__floor__()), 65536)
        lp = logs(p)[1]
        u_min = motion(p, d_min)
        ok = False
        for tab in tabs:
            Hs = {m: budget(tab, lp, m) for m in motions}
            us = {m: motion(p, m) for m in motions}
            # Single-budget upper bound on all ordinary terms; the full-sum test includes motion 0 (the identity).
            pay_all = max(Hs[m] * pu(us[m], a_num, a_den) for m in motions)
            pay_cut = max(Hs[m] * pu(min(us[m], p / K), a_num, a_den) for m in motions)
            if max(budget(tab, lp, 0), max(Hs.values())) <= lo or 1 + pay_all <= lo or 1 + u_min + pay_cut <= lo:
                ok = True
                break
        need(ok, ("interval failed", n, float(lo), float(p)))
        lo = p


# Exact Gaussian-rational complex PSD sanity test
def addc(z, w):
    return z[0] + w[0], z[1] + w[1]


def mulc(z, w):
    return z[0] * w[0] - z[1] * w[1], z[1] * w[0] + z[0] * w[1]


def cjc(z):
    return z[0], -z[1]


def dotc(u, v):
    return addc(mulc(cjc(u[0]), v[0]), mulc(cjc(u[1]), v[1]))


def absup(z):
    q = F(z[0] ** 2 + z[1] ** 2)
    den = 1 << 36
    t = isqrt(q.numerator * den * den // q.denominator)
    return F(t + int(t * t * q.denominator < q.numerator * den * den), den)


def sanity(G, anchor):
    n = len(anchor)
    pairs = [(i, j) for i, j in enumerate(anchor) if i < j]
    four = sum((list(x) for x in pairs[:2]), [])
    blocks = [four] + [list(x) for x in pairs[2:]]
    active = set(sum(blocks, []))
    blocks += [[x] for x in range(n) if x not in active]
    labels = [None] * n
    for b, S in enumerate(blocks):
        for x in S:
            labels[x] = b
    local = [g for g in G if all(labels[i] == labels[j] for i, j in enumerate(g))]
    need(anchor in local, "anchor in local")
    for sgn in (-1, 1):
        V = [
            ((F(1), F(0)), (F(0), F(0))),
            ((F(3, 5), F(0)), (F(4, 5), F(0))),
            ((F(4, 5), F(0)), (F(-3, 5), F(0))),
            ((F(0), F(5 * sgn, 13)), (F(12, 13), F(0))),
        ]
        mat = [[dotc(u, v) for v in V] for u in V]
        pe = (F(0), F(0))
        for p in permutations(range(4)):
            z = (F(1), F(0))
            for i, j in enumerate(p):
                z = mulc(z, mat[i][j])
            pe = addc(pe, z)
        need(pe[1] == 0, "real permanent")
        r = F(20, 29)
        P = pe[0] * (1 + r * r) ** (len(pairs) - 2)
        w = {(x, y): absup(mat[i][j]) for i, x in enumerate(four) for j, y in enumerate(four)}
        total = sum(prod(w.get((i, j), F(1) if i == j else r) for i, j in enumerate(g)) for g in local)
        need(1 < total <= P, ("sanity", total, P))


SPECS = [
    (
        13, 7, "PSL(3,3)", 5616, (13, 12, 9, 4), 8, 96, 4,
        [
            [1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 5, 6, 7],
            [2, 5, 8, 11, 1, 4, 3, 7, 10, 13, 6, 12, 9],
        ],
    ),
    (
        10, 4, "PGL(2,9)", 720, (10, 9, 8), 8, 48, 4,
        [
            [2, 3, 1, 5, 6, 4, 8, 9, 7, 10],
            [1, 6, 8, 9, 2, 4, 5, 7, 3, 10],
            [10, 2, 3, 7, 6, 5, 4, 9, 8, 1],
        ],
    ),
    (
        10, 6, "M(10)", 720, (10, 9, 8), 8, 48, 4,
        [
            [2, 3, 1, 5, 6, 4, 8, 9, 7, 10],
            [1, 4, 7, 3, 6, 9, 2, 5, 8, 10],
            [1, 9, 5, 6, 2, 7, 8, 4, 3, 10],
            [10, 2, 3, 7, 6, 5, 4, 9, 8, 1],
        ],
    ),
]


def verify_group(n, gid, name, order, chain, d_min, K, D0, gens):
    G = allperms(n, gens)
    need(len(G) == order, ("order", n, gid, len(G)))
    # Verify 2-transitivity!
    pairs_hit = {(g[0], g[1]) for g in G}
    need(len(pairs_hit) == n * (n - 1), ("2-transitive", n, gid))
    # Verify an explicit ordered base achieves the exact stabilizer chain orbit lengths!
    cur = G
    chosen = []
    for want_sz in chain:
        found = None
        for pt in range(n):
            if pt in chosen:
                continue
            orb_sz = len({g[pt] for g in cur})
            if orb_sz == want_sz:
                found = pt
                break
        need(found is not None, ("chain step", n, gid, want_sz))
        chosen.append(found)
        cur = [g for g in cur if g[found] == found]
    need(len(cur) == 1, ("trivial final stabilizer", n, gid, len(cur)))

    invs = []
    motions = set()
    for g in G[1:]:
        ls = stats(g)
        m = sum(ls)
        need(m >= d_min, ("motion", n, gid, ls))
        motions.add(m)
        if max(ls) == 2:
            invs.append(g)
        else:
            need(prod(cyc_R(l) for l in ls) >= K, ("noninv R", n, gid, ls))
    for i, g in enumerate(invs):
        for j in range(i):
            need(overlay2(g, invs[j]) >= K * K, ("inv overlay", n, gid))
    sanity(G, invs[0])
    certify_analytic(n, chain, order, sorted(motions), K, D0)
    print(f"  CERTIFIED ({n:2d},{gid:2d}) {name:10s} | |G|={order:4d} chain={chain} d={d_min} K={K} E=1")
    return G


def main():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    need(sum(isinstance(n, ast.Assert) for n in ast.walk(tree)) == 0, "no bare asserts")
    groups = {}
    for spec in SPECS:
        groups[(spec[0], spec[1])] = verify_group(*spec)
    # Also verify (10, 3) A_6 is the index-2 even subgroup of (10, 4) PGL(2,9)
    a6 = [g for g in groups[(10, 4)] if sum(l - 1 for l in stats(g)) % 2 == 0]
    need(len(a6) == 360, "A6 index-2 subgroup")
    print("  CERTIFIED (10, 3) A_6        | |G|= 360 index-2 even subgroup of (10, 4) PGL(2,9)")
    print("PASS: ALL 4 CHAIN-CERTIFIED GROUPS VERIFIED: (13,7) (10,4) (10,6) (10,3)")


if __name__ == "__main__":
    main()
