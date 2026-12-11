#!/usr/bin/env python3
"""Exact rational certification (zero floats, zero bare asserts) of
  (10, 2) S_5  [order 120, acting on the 10 unordered pairs of {0,1,2,3,4}]
via exact motion-only bounds, cycle permanent ratios, exact pairwise
involution overlay tradeoff (convex-endpoint maximization on piecewise smooth
intervals of t = max_{g in inv(G)} |A_g|), and the 1-transitive base-3
z-shifted radial tilted Gaussian bound on non-involutions.
"""
import ast
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import prod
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


def ff(d: F, const: F) -> int:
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
    return sorted(ls)


def build_S5_deg10():
    pairs = list(combinations(range(5), 2))
    pidx = {p: i for i, p in enumerate(pairs)}
    G = [
        bytes(pidx[tuple(sorted((perm[a], perm[b])))] for a, b in pairs)
        for perm in permutations(range(5))
    ]
    need(len(G) == 120 and len(set(G)) == 120, "S5 order 120")
    need(len({g[0] for g in G}) == 10, "transitive on 10 pts")
    # Verify explicit base of size k = 3: points (0, 1, 2) = {0,1}, {0,2}, {0,3}
    stab = [g for g in G if g[0] == 0 and g[1] == 1 and g[2] == 2]
    need(len(stab) == 1, ("base size 3 failed", len(stab)))
    return G


def verify_group_combinatorics(G):
    hist = Counter(tuple(stats(g)) for g in G[1:])
    need(
        hist
        == {
            (2, 2, 2): 10,
            (2, 2, 2, 2): 15,
            (2, 4, 4): 30,
            (3, 3, 3): 20,
            (3, 6): 20,
            (5, 5): 24,
        },
        ("unexpected cycle hist", hist),
    )
    noninv_R = Counter()
    for g in G[1:]:
        ls = stats(g)
        if max(ls) > 2:
            R = prod(cyc_R(l) for l in ls)
            noninv_R[(sum(ls), R)] += 1
    need(
        noninv_R == {(9, 216): 20, (9, 144): 20, (10, 288): 30, (10, 144): 24},
        ("unexpected noninv_R", noninv_R),
    )
    inv6 = [g for g in G[1:] if stats(g) == [2, 2, 2]]
    inv8 = [g for g in G[1:] if stats(g) == [2, 2, 2, 2]]
    need(len(inv6) == 10 and len(inv8) == 15, "involution counts")
    for g in inv6:
        c6 = Counter(overlay2(g, h) for h in inv6 if h != g)
        c8 = Counter(overlay2(g, h) for h in inv8)
        need(c6 == {4096: 6, 2304: 3}, ("inv6->inv6 hist", c6))
        need(c8 == {2304: 9, 4096: 6}, ("inv6->inv8 hist", c8))
    for g in inv8:
        c6 = Counter(overlay2(g, h) for h in inv6)
        c8 = Counter(overlay2(g, h) for h in inv8 if h != g)
        need(c6 == {2304: 6, 4096: 4}, ("inv8->inv6 hist", c6))
        need(c8 == {4096: 8, 9216: 6}, ("inv8->inv8 hist", c8))


def build_base3_table(z: F):
    """Outward-rounded upper envelope M_s >= max_{d in [1, 10]} (3 log(d - 1 + z) - s f_10(d))."""
    n, k = 10, 3
    const = radial(n)
    W = 160
    slopes = range(32)
    Ms = [None] * len(slopes)
    # On [b/W, (b+1)/W]: f_10(d) >= ff(b/W, const) (since f_10 is increasing on [1, n]),
    # and log(d - 1 + z) <= logs((b+1)/W - 1 + z)[1].
    for b in range(W, n * W):
        fv = ff(F(b, W), const)
        lu = logs(F(b + 1, W) - 1 + z)[1]
        for s in slopes:
            y = k * lu - s * fv
            if Ms[s] is None or Ms[s] < y:
                Ms[s] = y
    return (z, Ms)


def base3_noninv_bound(tab, p_hi: F, u9: F) -> F:
    """
    Exact upper bound on sum_{g non-inv} |A_g| using base size k = 3 and fix(g) <= 1:
      sum_{g non-inv} |A_g| <= min(u9, p_hi/144)^{2/5} * z^{-3/10} * exp(min_s (s*log(p_hi)/10 + M_s)).
    """
    z, Ms = tab
    lp = logs(p_hi)[1]
    best = min(F(s * lp, 10) + Ms[s] for s in range(len(Ms)))
    bias = F(-3 * logs(z)[0], 10)
    cap = min(u9, p_hi / 144)
    return pu(cap, 2, 5) * eu(best + bias)


def max_inv_sum_exact(p_hi: F, u6: F, u8: F) -> F:
    p2 = p_hi * p_hi
    R_list = (2304, 4096, 9216)
    sqrt_R = {2304: 48, 4096: 64, 9216: 96}

    def eval_A(t: F) -> F:
        if t == 0:
            return F(0)
        c2304 = p2 / (2304 * t)
        c4096 = p2 / (4096 * t)
        return (
            t
            + 3 * min(t, u6, c2304)
            + 6 * min(t, u6, c4096)
            + 9 * min(t, u8, c2304)
            + 6 * min(t, u8, c4096)
        )

    def eval_B(t: F) -> F:
        if t == 0:
            return F(0)
        c2304 = p2 / (2304 * t)
        c4096 = p2 / (4096 * t)
        c9216 = p2 / (9216 * t)
        return (
            t
            + 6 * min(t, u6, c2304)
            + 4 * min(t, u6, c4096)
            + 8 * min(t, u8, c4096)
            + 6 * min(t, u8, c9216)
        )

    pts = {F(0), u6, u8}
    for R in R_list:
        pts.add(p_hi / sqrt_R[R])
        if u6 > 0:
            pts.add(p2 / (R * u6))
        if u8 > 0:
            pts.add(p2 / (R * u8))

    best = F(0)
    for t in pts:
        if 0 <= t <= u6:
            v = eval_A(t)
            if v > best:
                best = v
        if 0 <= t <= u8:
            v = eval_B(t)
            if v > best:
                best = v
    return best


def certify_all_P():
    # 1) Small-P analytic regime P in (1, 17/16]:
    need(F(119, 27 * 256) < F(1), "small-P regime")

    # 2) Large-P analytic regime P >= 120: trivial |G| = 120 <= P!
    #    (Also check asymptotic direct overlay slope < 1!)
    asym_A = F(1 + 3 + 9, 48) + F(6 + 6, 64) + F(20, 216) + F(20, 144) + F(30, 288) + F(24, 144)
    asym_B = F(6, 48) + F(1 + 4 + 8, 64) + F(6, 96) + F(20, 216) + F(20, 144) + F(30, 288) + F(24, 144)
    need(asym_A < 1 and asym_B < 1, ("asymptotic", asym_A, asym_B))

    tabs = [build_base3_table(F(1, 2)), build_base3_table(F(1))]

    # 3) Exact interval cover on [17/16, 120]:
    lo = F(17, 16)
    lim = F(120)
    steps = 0
    max_ratio = F(0)
    while lo < lim:
        hi = min(lim, lo + F(max(1, (lo * 128).__floor__()), 16384))
        u6 = motion(hi, 6)
        u8 = motion(hi, 8)
        u9 = motion(hi, 9)
        u10 = motion(hi, 10)
        s_inv = max_inv_sum_exact(hi, u6, u8)
        s_non = min(
            20 * min(u9, hi / 216)
            + 20 * min(u9, hi / 144)
            + 30 * min(u10, hi / 288)
            + 24 * min(u10, hi / 144),
            *(base3_noninv_bound(tab, hi, u9) for tab in tabs),
        )
        tot = 1 + s_inv + s_non
        need(tot <= lo, ("interval failed", float(lo), float(hi), float(tot)))
        ratio = tot / lo
        if ratio > max_ratio:
            max_ratio = ratio
        lo = hi
        steps += 1
    print(
        f"CERTIFIED (10, 2) S_5 | |G|=120 | intervals={steps} | "
        f"max_ratio={float(max_ratio):.6f} < 1 | asym={asym_A} ({float(asym_A):.6f})"
    )


def main():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    need(sum(isinstance(n, ast.Assert) for n in ast.walk(tree)) == 0, "no bare asserts")
    G = build_S5_deg10()
    verify_group_combinatorics(G)
    certify_all_P()
    print("PASS: (10, 2) S_5 EXACT RATIONAL CERTIFICATION COMPLETE")


if __name__ == "__main__":
    main()
