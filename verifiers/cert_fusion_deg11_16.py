#!/usr/bin/env python3
"""Exact rational certification (zero floats, zero bare asserts) of 5 additional
non-solvable primitive groups via the fusion of:
  1. Tilted Complex Gaussian Permanent Bound: (log P)/n >= (1 + 1/D) log(1 + D) - 79/50;
  2. Exact Motion-Only Bound: P >= (1 + B_g^(2/m))^(m/2) (via L(s) >= (1 + s)^(3/2));
  3. Exact 4-cycle bound P_4 >= 12 B_{C_4} + Heavy-Term List-Size Overlay (E = 1).

Certifies absolute monomial dominance sum_{g in G} |A_g| <= per(A) for:
  - (11,  5) PSL(2, 11)             [order    660, k=3, d= 8, K= 64, E=1]
  - (16, 12) 2^4 : (A_5 : S_3)      [order  5,760, k=4, d=12, K=470, E=1]
  - (16, 17) 2^4 : A_6              [order  5,760, k=4, d=12, K=470, E=1]
  - (16, 18) 2^4 : S_5              [order  1,920, k=4, d= 8, K=192, E=1]
  - (16, 20) 2^4 : A_7              [order 40,320, k=4, d=12, K=470, E=1]
"""
import ast
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import isqrt, prod
from pathlib import Path


def ck(ok, msg="certificate failure"):
    if not ok:
        raise ArithmeticError(str(msg))


def smalllog(x: Q):
    t = (x - 1) / (x + 1)
    v = t
    z = Q(0)
    for i in range(16):
        z += 2 * v / (2 * i + 1)
        v *= t * t
    return z, z + 2 * v / (33 * (1 - t * t))


LG2 = smalllog(Q(2))


def logs(x):
    x = Q(x)
    ck(x >= 1, ("log domain", x))
    j = x.numerator.bit_length() - x.denominator.bit_length()
    if (1 << j) > x:
        j -= 1
    z, w = smalllog(x / (1 << j))
    z += j * LG2[0]
    w += j * LG2[1]
    den = 10**12
    return Q(z * den // 1, den), Q(-((-w) * den // 1), den)


def flow(x: Q) -> Q:
    return (1 + 1 / x) * logs(1 + x)[0] - Q(79, 50)


def rootup(x: Q, n: int) -> Q:
    den = 65536
    y = x * (den ** n)
    lo, hi = 0, den
    while hi ** n < y:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** n < y:
            lo = mid
        else:
            hi = mid
    r = Q(hi, den)
    ck(r ** n >= x, ("rootup", x, n))
    return r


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


def stats(g):
    n = len(g)
    seen = 0
    fix = 0
    ls = []
    for i in range(n):
        if (seen >> i) & 1:
            continue
        if g[i] == i:
            fix |= 1 << i
            continue
        j = i
        m = 0
        while not ((seen >> j) & 1):
            seen |= 1 << j
            j = g[j]
            m += 1
        ls.append(m)
    return fix, ls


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


# Gaussian rational complex PSD sanity test
def addc(z, w):
    return z[0] + w[0], z[1] + w[1]


def mulc(z, w):
    return z[0] * w[0] - z[1] * w[1], z[1] * w[0] + z[0] * w[1]


def cjc(z):
    return z[0], -z[1]


def dotc(u, v):
    return addc(mulc(cjc(u[0]), v[0]), mulc(cjc(u[1]), v[1]))


def absup(z):
    q = Q(z[0] ** 2 + z[1] ** 2)
    den = 1 << 36
    t = isqrt(q.numerator * den * den // q.denominator)
    return Q(t + int(t * t * q.denominator < q.numerator * den * den), den)


def permterm(mat, p):
    z = (Q(1), Q(0))
    for i, j in enumerate(p):
        z = mulc(z, mat[i][j])
    return z


def sanity(group, anchor):
    n = len(anchor)
    pairs = [(i, j) for i, j in enumerate(anchor) if i < j]
    ck(len(pairs) >= 2 and all(anchor[anchor[i]] == i for i in range(n)), "anchor involution")
    four = sum((list(x) for x in pairs[:2]), [])
    blocks = [four] + [list(x) for x in pairs[2:]]
    active = set(sum(blocks, []))
    blocks += [[x] for x in range(n) if x not in active]
    labels = [None] * n
    for b, S in enumerate(blocks):
        for x in S:
            labels[x] = b
    local = [g for g in group if all(labels[i] == labels[j] for i, j in enumerate(g))]
    ck(anchor in local, "anchor in local")
    for sgn in (-1, 1):
        V = [
            ((Q(1), Q(0)), (Q(0), Q(0))),
            ((Q(3, 5), Q(0)), (Q(4, 5), Q(0))),
            ((Q(4, 5), Q(0)), (Q(-3, 5), Q(0))),
            ((Q(0), Q(5 * sgn, 13)), (Q(12, 13), Q(0))),
        ]
        mat = [[dotc(u, v) for v in V] for u in V]
        pe = (Q(0), Q(0))
        for p in permutations(range(4)):
            pe = addc(pe, permterm(mat, p))
        ck(pe[1] == 0, "real permanent")
        r = Q(20, 29)
        P = pe[0] * (1 + r * r) ** (len(pairs) - 2)
        w = {(x, y): absup(mat[i][j]) for i, x in enumerate(four) for j, y in enumerate(four)}
        total = sum(prod(w.get((i, j), Q(1) if i == j else r) for i, j in enumerate(g)) for g in local)
        ck(1 < total <= P, ("sanity dominance", total, P))


SPECS = [
    (
        11, 5, "PSL(2,11)", 660, 3, 8, 64, 1, Q(7, 2),
        [
            [5, 4, 10, 2, 1, 6, 11, 8, 9, 3, 7],
            [1, 2, 11, 7, 3, 8, 9, 10, 4, 6, 5],
        ],
    ),
    (
        16, 12, "2^4:(A5:S3)", 5760, 4, 12, 470, 1, Q(7, 2),
        [
            [1, 10, 2, 9, 3, 12, 4, 11, 5, 14, 6, 13, 7, 16, 8, 15],
            [1, 2, 12, 11, 13, 14, 8, 7, 9, 10, 4, 3, 5, 6, 16, 15],
            [2, 1, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13, 16, 15],
        ],
    ),
    (
        16, 17, "2^4:A6", 5760, 4, 12, 470, 1, Q(7, 2),
        [
            [1, 11, 4, 10, 2, 12, 3, 9, 5, 15, 8, 14, 6, 16, 7, 13],
            [1, 14, 11, 8, 4, 15, 10, 5, 3, 16, 9, 6, 2, 13, 12, 7],
            [2, 1, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13, 16, 15],
        ],
    ),
    (
        16, 18, "2^4:S5", 1920, 4, 8, 192, 1, Q(7, 2),
        [
            [1, 16, 2, 15, 3, 14, 4, 13, 5, 12, 6, 11, 7, 10, 8, 9],
            [1, 16, 3, 14, 5, 12, 7, 10, 9, 8, 11, 6, 13, 4, 15, 2],
            [2, 1, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13, 16, 15],
        ],
    ),
    (
        16, 20, "2^4:A7", 40320, 4, 12, 470, 1, Q(7, 2),
        [
            [1, 4, 2, 3, 13, 16, 14, 15, 5, 8, 6, 7, 9, 12, 10, 11],
            [1, 5, 12, 16, 3, 7, 10, 14, 9, 13, 4, 8, 11, 15, 2, 6],
            [2, 1, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13, 16, 15],
        ],
    ),
]


def certify_analytic():
    # 1. Verify Euler-Mascheroni bound gamma < 29/50 (hence 1 + gamma < 79/50)
    ck(sum(Q(1, j) for j in range(1, 257)) - logs(256)[0] < Q(29, 50), "gamma bound")
    # 2. Verify R2-Slot C's exact 3-path inequality L(s) >= (1+s)^(3/2) on [0, 1]:
    #    On [0, 1/3]: L(s) - (1 + 3s/2 + 3s^2/8) = s(4 - 11s)/8 >= 0 (4 - 11/3 = 1/3 > 0).
    #    On [1/3, 1]: 2 - 4s + 8s^2 - (1 + 3s/2 + 3s^2/8) = 1 - 11s/2 + 61s^2/8, disc = (11/2)^2 - 4*61/8 = -1/4 < 0!
    ck(Q(4) - Q(11, 3) > 0, "L(s) interval 1")
    ck(Q(11, 2) ** 2 - 4 * Q(61, 8) < 0, "L(s) interval 2")

    # Precompute F(D) table on [1, 4] at step 1/1024
    fs = [flow(Q(i, 1024)) for i in range(1024, 4097)]

    for n, gid, name, order, k, d, K, E, D0, _ in SPECS:
        s = d // 2
        ck(2 * s == d and E == 1, ("even motion", n, gid))
        # High-P cutoff: P >= D0^k closed by F(D0) > (k/n) log D0 and F'(log D0) > k/n
        ck(flow(D0) > Q(k, n) * logs(D0)[1], ("high-P value", n, gid))
        ck(1 - logs(1 + D0)[1] / D0 > Q(k, n), ("high-P slope", n, gid))

        num = n - 2 * k
        ck(num > 0 and s * num >= n, ("exponent check", n, gid))

        # Small-P cutoff (1, P_small]: on (1, P_small], by concavity of P^(1/s),
        # P^(1/s) - 1 <= (P - 1)/s, so b_all <= ((P - 1)/s)^s, hence
        # (D^k - 1) * b_all^(num/n) / (P - 1) <= (D(P_small)^k - 1) * (P_small - 1)^(s*num/n - 1) / s^(s*num/n)!
        # Using 1-factorization D(P) <= 1 + (2*m_fac / (n * log 2)) * log(P) <= 1 + (2*m_fac / (n * log 2)) * (P - 1)
        m_fac = (n - 1) if n % 2 == 0 else n
        P_small = Q(17, 16)
        D_sm_1f = 1 + (Q(2 * m_fac, n) / LG2[0]) * logs(P_small)[1]
        # Verify (D_sm_1f^k - 1)^n * (P_small - 1)^(s*num - n) <= s^(s*num)
        ck(
            ((D_sm_1f ** k - 1) ** n) * ((P_small - 1) ** (s * num - n)) <= Q(s) ** (s * num),
            ("small-P", n, gid),
        )

        # Cover [P_small, D0^k] by fine dyadic-grid intervals
        lim = D0 ** k
        # Start from P_small = 17/16 up to 2 in steps of 1/64, then dyadic up to lim!
        intervals = []
        cur = P_small
        while cur < 2:
            nxt = min(Q(2), cur + Q(1, 64))
            intervals.append((cur, nxt))
            cur = nxt
        pow2 = Q(2)
        step = 256
        while pow2 < lim:
            for t in range(step):
                lo = pow2 * Q(step + t, step)
                if lo >= lim:
                    break
                hi = min(lim, lo + pow2 / step)
                intervals.append((lo, hi))
            pow2 *= 2

        idx = 0
        for lo, hi in intervals:
            y = logs(hi)[1] / n
            while idx < len(fs) and fs[idx] <= y:
                idx += 1
            D_g = min(D0, Q(1024 + idx, 1024))
            D_1f = 1 + (Q(2 * m_fac, n) / LG2[0]) * logs(hi)[1]
            vmax = min(D_g, D_1f)
            budget = vmax ** k - 1
            if budget <= lo - 1:
                continue
            ball = min(Q(1), (rootup(hi, s) - 1) ** s)
            if (budget ** n) * (ball ** num) <= (lo - 1) ** n:
                continue
            rem = lo - 1 - E * ball
            ck(
                rem > 0 and (budget ** n) * (min(Q(1), hi / K) ** num) <= rem ** n,
                ("interval failed", n, gid, float(lo), float(hi)),
            )


def certify_groups():
    for n, gid, name, order, k, d, K, E, D0, gens in SPECS:
        G = allperms(n, gens)
        ck(len(G) == order and len({g[0] for g in G}) == n, ("order/transitive", n, gid))
        fixed = set()
        invs = []
        anchor = None
        for g in G[1:]:
            f, ls = stats(g)
            m = n - f.bit_count()
            ck(m >= d, ("motion", n, gid, m, d))
            if n - m >= k:
                fixed.add(f)
            if max(ls) > 2:
                ck(prod(cyc_R(j) for j in ls) >= K, ("noninv R", n, gid, ls))
            else:
                anchor = g
                invs.append(g)
        # Base size <= k
        def good(B):
            b = sum(1 << x for x in B)
            return not any((f & b) == b for f in fixed)

        ck(any(good(B) for B in combinations(range(n), k)), ("base size", n, gid, k))
        # Pairwise involution overlay >= K^2 (certifies E = 1!)
        for i, g in enumerate(invs):
            for j in range(i):
                ck(overlay2(g, invs[j]) >= K * K, ("inv overlay", n, gid))
        sanity(G, anchor)
        print(f"  CERTIFIED ({n:2d},{gid:2d}) {name:14s} | |G|={order:5d} k={k} d={d:2d} K={K:3d} E={E} (invs={len(invs)})")


def main():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    ck(sum(isinstance(n, ast.Assert) for n in ast.walk(tree)) == 0, "no bare asserts")
    certify_analytic()
    certify_groups()
    print("PASS: ALL 5 FUSED GROUPS EXACT-RATIONALLY CERTIFIED: (11,5) (16,12) (16,17) (16,18) (16,20)")


if __name__ == "__main__":
    main()
