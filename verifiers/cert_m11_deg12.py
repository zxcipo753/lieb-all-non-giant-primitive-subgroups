#!/usr/bin/env python3
"""Exact rational certification (zero floats, zero bare asserts) of
  (12, 1) M(11)  [order 7,920, 3-transitive degree-12 action, chain (12, 11, 10, 6)]
via R4-Slot A's Half-Moment Involution Incidence Theorem (two distinct disjoint
transpositions occur in at most one involution => sum_{inv} B_g^{1/2} <= (5/72) E^2),
combined simultaneously (via dual Lagrange weights T, U) with the without-replacement
stabilizer-chain budget with log-tangent 1/(1 + J_m) bonus, concavity of log(d+v) in
F(d) for v <= 3/2, sorted-row cap b(P), and exact [3^3], [5^2], [2,3,6], [11], [2^2,4^2], [4,8]
cycle permanent bounds.
"""
import ast
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt, prod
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
    if x <= 0:
        return F(0)
    return eu(F(logs(x)[1] * a, b))


def sqrt_up(x: F) -> F:
    need(x >= 0, "sqrt domain")
    if x == 0:
        return F(0)
    den = 1 << 36
    num = ceil_f(x * den * den)
    t = isqrt(num)
    if t * t < num:
        t += 1
    return F(t, den)


def motion(p: F, m: int) -> F:
    y = pu(p, 2, m) - 1
    return min(F(1), pu(max(y, F(0)), m, 2))


def F_bounds(d: F):
    """Return outward interval (F_lo, F_hi) for F(d) = (1 + 1/d) log(1 + d) in units of U."""
    lo, hi = logs(1 + d)
    c = 1 + F(1) / d
    return c * lo, c * hi


def radial_lo(n: int) -> F:
    """Lower bound on C_n = (1/n) sum_{j=n}^{2n-1} log(j) - H_{n-1} - 2 log 2 in units of U."""
    return (
        F(sum(logs(j)[0] for j in range(n, 2 * n)), n)
        - U * sum((F(1, j) for j in range(1, n)), F(0))
        - 2 * H2
    )


def solve_D_up(n: int, c_lo: F, p_hi: F) -> F:
    """Return exact rational D_hi >= D where F(D) + C_n = log(p_hi)/n."""
    # Need F_lo(D_hi) + c_lo >= logs(p_hi)[1] / n (since F is strictly increasing)
    target = F(logs(p_hi)[1], n) - c_lo
    if F_bounds(F(1))[0] >= target:
        return F(1)
    lo, hi = F(1), F(n)
    if F_bounds(hi)[0] < target:
        return hi
    for _ in range(36):
        mid = (lo + hi) / 2
        if F_bounds(mid)[0] >= target:
            hi = mid
        else:
            lo = mid
    need(F_bounds(hi)[0] >= target, "D_hi check")
    return hi


def sorted_row_cap(n: int, p_hi: F) -> F:
    """Exact rational upper bound b >= d_i for all rows i when P <= p_hi."""
    rem = F(1)
    prev = F(1)
    for j in range(1, n):
        cp = min(F(1), p_hi / factorial(j + 1))
        val = min(F(1), cp / prev)
        rem += val
        prev *= val
    return min(F(n), rem)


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


def build_and_verify_m11_deg12():
    n = 12
    gens_1based = [
        [5, 9, 8, 2, 7, 6, 1, 10, 4, 3, 11, 12],
        [1, 6, 5, 7, 3, 2, 4, 8, 10, 9, 11, 12],
        [11, 7, 5, 6, 3, 4, 2, 8, 9, 10, 1, 12],
        [1, 5, 6, 7, 2, 3, 4, 8, 9, 10, 12, 11],
    ]
    eye = bytes(range(n))
    tables = [bytes([x - 1 for x in g]) + bytes(range(n, 256)) for g in gens_1based]
    seen = {eye}
    G = [eye]
    for g in G:
        for tab in tables:
            h = g.translate(tab)
            if h not in seen:
                seen.add(h)
                G.append(h)
    need(len(G) == 7920, ("order", len(G)))

    # Verify 2-transitivity (in fact 3-transitive) and explicit stabilizer chain (12, 11, 10, 6)
    need(len({(g[0], g[1]) for g in G}) == 12 * 11, "2-transitive")
    chain = (12, 11, 10, 6)
    cur = G
    chosen = []
    for want in chain:
        found = next((pt for pt in range(n) if pt not in chosen and len({g[pt] for g in cur}) == want), None)
        need(found is not None, ("chain step", want))
        chosen.append(found)
        cur = [g for g in cur if g[found] == found]
    need(len(cur) == 1, "trivial final stabilizer")

    # Verify exact cycle-type inventory
    hist = Counter(tuple(stats(g)) for g in G[1:])
    need(
        hist
        == {
            (2, 2, 2, 2): 165,
            (2, 2, 4, 4): 990,
            (2, 3, 6): 1320,
            (3, 3, 3): 440,
            (4, 8): 1980,
            (5, 5): 1584,
            (11,): 1440,
        },
        ("inventory", hist),
    )

    # Verify non-involution cycle ratios
    for g in G[1:]:
        ls = stats(g)
        m = sum(ls)
        if m == 11:
            need(prod(cyc_R(l) for l in ls) >= 288, ("m=11 R", ls))
        elif m == 12:
            need(prod(cyc_R(l) for l in ls) >= 576, ("m=12 R", ls))

    # Verify involution pair-uniqueness AND pairwise overlay >= 4096 = 64^2
    invs = [g for g in G[1:] if stats(g) == [2, 2, 2, 2]]
    need(len(invs) == 165, "165 involutions")
    seen_pairs = set()
    for g in invs:
        ts = [(i, g[i]) for i in range(n) if i < g[i]]
        need(len(ts) == 4, "4 transpositions")
        for a in range(4):
            for b in range(a + 1, 4):
                key = (ts[a], ts[b])
                need(key not in seen_pairs, ("duplicate pair", key))
                seen_pairs.add(key)
    need(len(seen_pairs) == 165 * 6, "990 unique pairs")
    for i, g in enumerate(invs):
        for j in range(i):
            need(overlay2(g, invs[j]) >= 4096, ("inv overlay", i, j))
    return G


def cap_55_up(p_hi: F) -> F:
    """Exact rational upper bound on B_g for [5,5] using P >= 16 B^{2/5}(1 + B^{1/5})^2."""
    # B^{1/5} (1 + B^{1/5}) <= sqrt(p_hi)/4 => B^{1/5} <= (-1 + sqrt(1 + sqrt(p_hi))) / 2
    s1 = sqrt_up(p_hi)
    s2 = sqrt_up(1 + s1)
    y = (s2 - 1) / 2
    return min(motion(p_hi, 10), y ** 5, p_hi / 144)


def certify_all_P():
    n = 12
    chain = (12, 11, 10, 6)
    k = len(chain)
    alphas = [F(s - 1, n - 1) for s in chain]
    # Check concavity condition v = z - 1 + (1 - alpha)/alpha <= 3/2 for all z <= 1:
    for al in alphas:
        need((1 - al) / al <= F(3, 2), ("concavity v <= 3/2", al))

    c_lo = radial_lo(n)
    F1_lo, F1_hi = F_bounds(F(1))
    f1_lo = F1_lo + c_lo

    # 1) Small-P analytic regime P in (1, 17/16]:
    #    Every non-identity element has motion m >= 8 => B_g <= (P^{1/4} - 1)^4 <= ((P-1)/4)^4.
    #    Sum_{g != e} B_g <= 7919 * (P-1)^4 / 256 <= 7919 / (256 * 16^3) * (P-1) < P-1!
    need(F(7919, 256 * (16 ** 3)) < F(1), "small-P")

    # 2) Large-P analytic regime P >= 7920: trivial |G| = 7920 <= P!

    # 3) Exact interval cover on [17/16, 7920]:
    zs = [F(1, 5), F(3, 10), F(2, 5), F(1, 2), F(7, 10), F(1)]
    lo = F(17, 16)
    lim = F(7920)
    steps = 0
    max_ratio = F(0)
    while lo < lim:
        hi = min(lim, lo + F(max(1, (lo * 64).__floor__()), 4096))
        D_hi = solve_D_up(n, c_lo, hi)
        b_hi = sorted_row_cap(n, hi)
        # Upper bound on E = sum_{i<j} x_{ij}:
        #   E <= (n/2) * (b_hi - 1) * (log(hi)/n - f_n(1)) / (F(b_hi) - F(1))
        # Use outward rounding: numerator up (logs(hi)[1]/n - f1_lo), denominator down (F_lo(b_hi) - F1_hi)!
        if b_hi > F(1):
            num_E = F(logs(hi)[1], n) - f1_lo
            den_E = F_bounds(b_hi)[0] - F1_hi
            need(den_E > 0, "den_E")
            E_hi = min(F(n * (n - 1), 2), F(n, 2) * (b_hi - 1) * max(F(0), num_E) / den_E)
        else:
            E_hi = F(0)
        M_hi = F(5, 72) * E_hi * E_hi

        u8 = motion(hi, 8)
        b8 = min(u8, hi / 64)
        c9 = min(motion(hi, 9), pu(hi / 216, 3, 2))
        c10 = cap_55_up(hi)
        c11 = min(motion(hi, 11), hi / 288)
        c12 = min(motion(hi, 12), hi / 576)
        # Edge-sum cap 2 log_2(hi) rounded UP:
        e_cap = F(2 * logs(hi)[1], L2)

        best = None
        for z in zs:
            L_b = [al * (b_hi + z - 1) + (1 - al) for al in alphas]
            L_D = [al * (D_hi + z - 1) + (1 - al) for al in alphas]
            prod_LD = prod(L_D)
            sum_coef = sum((1 - al) / lb for al, lb in zip(alphas, L_b))

            def get_H_up(m: int) -> F:
                h = n - m
                # J_m lower bound (using e_cap upper bound on 2 log_2(P), and L_b upper bound on L_alpha(d_i))
                Jm_lo = max(F(0), F(n - h * z - min(F(m), e_cap), n)) * sum_coef
                # z^{-k*h/n} = (1/z)^{h/3} rounded UP!
                z_fac = pu(F(1) / z, k * h, n) if h > 0 else F(1)
                return z_fac * prod_LD / (1 + Jm_lo)

            H8 = get_H_up(8)
            T_non = max(
                get_H_up(9) * pu(c9, 1, 3),
                get_H_up(10) * pu(c10, 1, 3),
                get_H_up(11) * pu(c11, 1, 3),
                get_H_up(12) * pu(c12, 1, 3),
            )
            # Notice for x in [0, B], x^{1/2} - (T/H8) x^{1/6} is convex in y = x^{1/2} (since y^{1/3} is concave!),
            # so max on [0, B] is max(0, B^{1/2} - (T/H8) B^{1/6})!
            # For rigorous outward rounding of B^{1/2} - (T/H8) B^{1/6}, we need B^{1/2} rounded UP and B^{1/6} rounded DOWN!
            # Even simpler: B^{1/6} >= B^{1/2} / pu(B, 1, 3) => (B^{1/2} - (T/H8) B^{1/6}) <= B^{1/2} * (1 - T / (H8 * pu(B, 1, 3)))!
            # Wait: check algebra! B^{1/6} = B^{1/2} / B^{1/3} >= B^{1/2} / pu(B, 1, 3) (exact!)!
            # Therefore max(0, B^{1/2} - (T/H8) B^{1/6}) <= sqrt_up(B) * max(0, 1 - T / (H8 * pu(B, 1, 3)))!!
            for heavy, B_cap in ((u8, b8), (F(0), u8)):
                if B_cap == 0:
                    cand = 1 + heavy + T_non
                    if best is None or cand < best:
                        best = cand
                    continue
                b_13 = pu(B_cap, 1, 3)
                b_12 = sqrt_up(B_cap)
                T_full = max(T_non, H8 * b_13)
                for T_val in (T_non, T_full):
                    U_val = b_12 * max(F(0), F(1) - T_val / (H8 * b_13))
                    cand = 1 + heavy + T_val + U_val * M_hi
                    if best is None or cand < best:
                        best = cand

        need(best <= lo, ("interval failed", float(lo), float(hi), float(best)))
        ratio = best / lo
        if ratio > max_ratio:
            max_ratio = ratio
        lo = hi
        steps += 1
    print(
        f"CERTIFIED (12, 1) M(11) | |G|=7920 | intervals={steps} | "
        f"max_ratio={float(max_ratio):.6f} < 1"
    )


def main():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    need(sum(isinstance(node, ast.Assert) for node in ast.walk(tree)) == 0, "no bare asserts")
    build_and_verify_m11_deg12()
    certify_all_P()
    print("PASS: (12, 1) M(11) EXACT RATIONAL CERTIFICATION COMPLETE")


if __name__ == "__main__":
    main()
