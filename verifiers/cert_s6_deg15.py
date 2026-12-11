#!/usr/bin/env python3
"""Exact rational certification (zero floats, zero bare asserts) of
  (15, 3) S_6  [order 720, acting on the 15 unordered pairs of {0..5}]
via 1-transitive base-4 radial tilted Gaussian bound + exact motion bound +
pairwise involution overlay K = 192 (min overlay2 = 36,864, min non-inv R = 1,296).
"""
import ast
from bisect import bisect_left
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import prod
from pathlib import Path


def need(ok, msg="certificate failed"):
    if not ok:
        raise ArithmeticError(str(msg))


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
    if x <= 0:
        return F(0)
    return eu(F(logs(x)[1] * a, b))


def motion(p: F, m: int) -> F:
    y = pu(p, 2, m) - 1
    return min(F(1), pu(max(y, F(0)), m, 2))


def F_lo(d: F) -> F:
    return (1 + F(1) / d) * logs(1 + d)[0]


def radial_lo(n: int) -> F:
    return (
        F(sum(logs(j)[0] for j in range(n, 2 * n)), n)
        - U * sum((F(1, j) for j in range(1, n)), F(0))
        - 2 * H2
    )


def solve_D_up(n: int, c_lo: F, p_hi: F) -> F:
    target = F(logs(p_hi)[1], n) - c_lo
    if F_lo(F(1)) >= target:
        return F(1)
    lo, hi = F(1), F(n)
    if F_lo(hi) < target:
        return hi
    for _ in range(36):
        mid = (lo + hi) / 2
        if F_lo(mid) >= target:
            hi = mid
        else:
            lo = mid
    need(F_lo(hi) >= target, "D_hi")
    return hi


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


def main():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    need(sum(isinstance(n, ast.Assert) for n in ast.walk(tree)) == 0, "no bare asserts")

    pairs = list(combinations(range(6), 2))
    pidx = {p: i for i, p in enumerate(pairs)}
    G = [
        bytes(pidx[tuple(sorted((perm[a], perm[b])))] for a, b in pairs)
        for perm in permutations(range(6))
    ]
    need(len(G) == 720 and len(set(G)) == 720, "S6 order 720")
    need(len({g[0] for g in G}) == 15, "transitive on 15 pts")
    # Explicit base of size k = 4: (0, 1, 2, 3)
    need(len([g for g in G if g[0] == 0 and g[1] == 1 and g[2] == 2 and g[3] == 3]) == 1, "base 4")

    invs = []
    n_m8 = 0
    for g in G[1:]:
        ls = stats(g)
        m = sum(ls)
        need(m >= 8, ("min motion 8", ls))
        if m == 8:
            n_m8 += 1
        else:
            need(m >= 12, ("next motion >= 12", ls))
        if max(ls) == 2:
            invs.append(g)
        else:
            need(prod(cyc_R(l) for l in ls) >= 192, ("noninv R >= 192", ls))
    need(n_m8 == 15, ("15 motion-8 elements", n_m8))
    for i, g in enumerate(invs):
        for j in range(i):
            need(overlay2(g, invs[j]) >= 192 * 192, ("inv overlay >= 192^2", i, j))

    # 1) Small-P analytic regime P in (1, 17/16]: 719 * ((P-1)/4)^4 < P-1
    need(F(719, 256 * (16 ** 3)) < F(1), "small-P")
    # 2) Large-P analytic regime P >= 720: trivial |G| = 720 <= P
    # 3) Exact interval cover on [17/16, 720]:
    c_lo = radial_lo(15)
    lo = F(17, 16)
    lim = F(720)
    steps = 0
    max_ratio = F(0)
    while lo < lim:
        hi = min(lim, lo + F(max(1, (lo * 32).__floor__()), 8192))
        D_hi = solve_D_up(15, c_lo, hi)
        u8 = motion(hi, 8)
        u12 = motion(hi, 12)
        cap = min(u8, hi / 192)
        b1 = 1 + u8 + (D_hi ** 4) * pu(cap, 7, 15)
        b2 = 1 + 15 * u8 + 704 * u12
        val = min(b1, b2)
        need(val <= lo, ("interval failed", float(lo), float(hi), float(val)))
        r = val / lo
        if r > max_ratio:
            max_ratio = r
        lo = hi
        steps += 1
    print(f"CERTIFIED (15, 3) S_6 | |G|=720 | K=192 | intervals={steps} | max_ratio={float(max_ratio):.6f} < 1")
    print("PASS: (15, 3) S_6 EXACT RATIONAL CERTIFICATION COMPLETE")


if __name__ == "__main__":
    main()
