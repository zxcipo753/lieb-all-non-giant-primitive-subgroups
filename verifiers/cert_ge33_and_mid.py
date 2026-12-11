#!/usr/bin/env python3
"""Exact rational certification of:
1. All 2,845 non-giant primitive subgroups of S_n for 33 <= n <= 531;
2. 36 of the 52 non-solvable non-giant primitive subgroups in 18 <= n <= 32 certified by T_exact <= 1;
3. Complete census reconciliation of all 188 non-giant primitive groups of degree 1 <= n <= 32
   (zero groups for 1 <= n <= 4; 95 solvable; 3 in 6 <= n <= 7; 36 via T_exact <= 1; 54 via
   the dedicated exact certificates in this directory).

Requires Python 3.10 or later (standard library only); zero bare assert statements (safe under -O).
Group metadata and conjugacy-class histograms are exported from GAP 4.16.1 PrimGrp
into primgrp_ge33_and_mid_data.json.gz.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import gzip
from itertools import combinations, product
import json
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
import time

HERE = Path(__file__).resolve().parent


def check(ok, msg):
    if not ok:
        raise RuntimeError(str(msg))


def ceildiv(a, b):
    return -(-a // b)


def ppower(q):
    for p in range(2, q + 1):
        if q % p == 0:
            t, f = q, 0
            while t % p == 0:
                t //= p
                f += 1
            check(t == 1, ("prime power", q))
            return p, f
    raise RuntimeError(("ppower", q))


def der_counts(m):
    d = [1, 0]
    for t in range(2, m + 1):
        d.append((t - 1) * (d[-1] + d[-2]))
    return [comb(m, t) * d[t] for t in range(m + 1)]


@lru_cache(None)
def cam_raw(m, k, r):
    d = comb(m, k)
    n = d ** r
    mot = 2 * comb(m - 2, k - 1) * (d ** (r - 1))
    size = (factorial(m) ** r) * factorial(r)
    if size <= 1 << ((mot + 2) // 3):
        return True
    if k == 1 or (r == 1 and k == 2):
        ct = der_counts(m)
        if r == 1:
            terms = [(ct[t], n - comb(m - t, 2) - t // 2) for t in range(2, m + 1)]
        else:
            terms = [
                (prod(ct[t] for t in ts), n - prod(m - t for t in ts))
                for ts in product(range(m + 1), repeat=r)
                if any(ts)
            ]
            terms.append((factorial(m) ** r * (factorial(r) - 1), n - d ** (r - 1)))
        return sum(ceildiv(count << 80, (1 << ((motion + 2) // 3)) - 1) for count, motion in terms if count) <= (1 << 80)
    return False


@lru_cache(None)
def alternatives(n):
    rows = []
    for m in range(5, n + 1):
        for k in range(1, (m - 1) // 2 + 1):
            d = comb(m, k)
            if d > n:
                break
            r, power = 1, d
            while power < n:
                power *= d
                r += 1
            if power == n and not (k == 1 and r == 1):
                lo = (factorial(m) // 2) ** r
                hi = (factorial(m) ** r) * factorial(r)
                rows.append((m, k, r, lo, hi))
    return tuple(rows)


@lru_cache(None)
def partitions(n, lo=1):
    if n == 0:
        return ((),)
    return tuple((j,) + t for j in range(lo, n + 1) for t in partitions(n - j, j))


@lru_cache(None)
def symmetric_classes(m):
    return [
        (p, factorial(m) // prod((j ** v) * factorial(v) for j, v in Counter(p).items()))
        for p in partitions(m)
    ]


def canon(p):
    a = []
    for j in p:
        start = len(a)
        a.extend(range(start + 1, start + j))
        a.append(start)
    return a


def parts_of(a):
    s = set()
    t = []
    for i in range(len(a)):
        if i in s:
            continue
        j, l = i, 0
        while j not in s:
            s.add(j)
            j = a[j]
            l += 1
        t.append(l)
    return tuple(sorted(t))


@lru_cache(None)
def subset_hist(m, k, alt):
    pts = list(combinations(range(m), k))
    index = {p: i for i, p in enumerate(pts)}
    h = Counter()
    for c, v in symmetric_classes(m):
        if alt and (m - len(c)) % 2:
            continue
        a = canon(c)
        t = parts_of([index[tuple(sorted(a[j] for j in x))] for x in pts])
        h[tuple(l for l in t if l > 1)] += v
    return h


def rawden(t):
    return prod(2 ** (j // 2) for j in t) - 1


def budget(h):
    terms = Counter()
    for t, v in h.items():
        if t:
            terms[rawden(t)] += v
    return sum((F(v, d) for d, v in terms.items()), F(0, 1))


@lru_cache(None)
def grid_upper(m):
    if cam_raw(m, 1, 2):
        return True
    cs = symmetric_classes(m)
    total = 0
    n = m * m
    odds = [[(i, c) for i, c in Counter(p).items() if i % 2] for p, v in cs]
    for j, (p, v) in enumerate(cs):
        for k in range(j + 1):
            q, w = cs[k]
            od = sum(a * b * gcd(s, t) for s, a in odds[j] for t, b in odds[k])
            if od < n:
                total += ceildiv((v * w * (1 + (j != k))) << 80, (1 << ((n - od) // 2)) - 1)
        a = canon(p)
        t = parts_of([m * a[y] + x for x in range(m) for y in range(m)])
        total += ceildiv((v * factorial(m)) << 80, rawden(t))
        if total > (1 << 80):
            return False
    return total <= (1 << 80)


def moment_test(n, o, rank, tr, motion, exp_floor=0):
    total = 0
    prev = 0
    for f in range(n - motion + 1):
        den = (1 << max(exp_floor, ceildiv(n - f, 3))) - 1
        cap = o - 1
        if f:
            cap = min(cap, (o - n) // f)
        if rank and f >= 2:
            cap = min(cap, (o * (rank - 1) - n * (n - 1)) // (f * (f - 1)))
        if tr >= 3 and f >= 3:
            fall = f * (f - 1)
            nf = n * (n - 1)
            for j in range(3, min(tr, f) + 1):
                fall *= f - j + 1
                nf *= n - j + 1
                cap = min(cap, (o - nf) // fall)
        if prev == 0:
            total += ceildiv(cap << 64, den)
        elif prev != den:
            total += ceildiv((cap * (prev - den)) << 64, prev * den)
        prev = den
    return total <= (1 << 64)


def projective_motion(n, desc):
    d, q = desc[1:3]
    p, e = ppower(q)
    fixed = (q ** (d - 1) - 1) // (q - 1) + 1
    if e > 1:
        b = max(p ** j for j in range(1, e) if e % j == 0)
        fixed = max(fixed, (b ** d - 1) // (b - 1))
    return n - fixed


def shortcut_verify(n, o, tag, desc, rank, tr, r):
    if tag in ("Prime", "1"):
        p, _ = ppower(n)
        mu = n - n // p
        floor = n // 4 if p == 2 else 0
    else:
        mu = ceildiv(n, 3)
        floor = 0
        for m, k, r0, lo, hi in alternatives(n):
            if o % lo == 0 and hi % o == 0:
                mu = min(mu, 2 * comb(m - 2, k - 1) * (comb(m, k) ** (r0 - 1)))
        if desc and tag not in ("sets", "subspaces"):
            mu = max(mu, projective_motion(n, desc))
            if desc[2] == 2:
                floor = (n + 1) // 4
    if o <= (1 << max(floor, ceildiv(mu, 3))):
        return "order"
    if moment_test(n, o, rank, tr, mu, floor):
        return "fixed-point moments"
    if tag == "sets" and desc[1][0] in ("Alt", "Sym"):
        m, k = desc[1][1], desc[2]
        if cam_raw(m, k, 1):
            return "subset support"
        if budget(subset_hist(m, k, desc[1][0] == "Alt")) <= 1:
            return "subset index"
    if tag == "4c":
        m = next(a for a in range(2, n + 1) if a ** r == n)
        if cam_raw(m, 1, r) or (r == 2 and grid_upper(m)):
            return "product index"
    return ""


def h_rat(t: F) -> F:
    if t <= F(1, 3):
        return 1 + 2 * t - t * t
    return 2 - 4 * t + 8 * t * t


def phi_rat(l: int, t: F) -> F:
    if l == 2:
        return 1 + t
    if l % 3 == 0:
        return h_rat(t) ** (l // 3)
    if l % 3 == 2:
        return (h_rat(t) ** (l // 3)) * (1 + t)
    return (h_rat(t) ** (l // 3 - 1)) * ((1 + t) ** 2)


def sqrt_ub_rat(t: F) -> F:
    num = t.numerator * (10 ** 12)
    den = t.denominator
    s = isqrt(num // den)
    if s * s * den < num:
        s += 1
    check(s * s * den >= num, ("sqrt_ub", t))
    return F(s, 10 ** 6)


def pow_half_ub(t: F, l: int) -> F:
    if l % 2 == 0:
        return t ** (l // 2)
    return (t ** (l // 2)) * sqrt_ub_rat(t)


def build_certified_beta(max_l: int = 136, M: int = 400):
    # Exact rational proof of (9 + sqrt(21))/2 > 679/100 <=> 21*2500 > 229^2
    check(21 * 2500 > 229 * 229, "beta_4 check")
    beta = {2: F(2, 1), 3: F(5, 1), 4: F(679, 100)}
    t0 = F(1, M)
    for l in range(5, max_l + 1):
        best_lb = t0 / pow_half_ub(t0, l)
        for k in range(1, M):
            ta = F(k, M)
            tb = F(k + 1, M)
            lb = (phi_rat(l, ta) - 1) / pow_half_ub(tb, l)
            if lb < best_lb:
                best_lb = lb
        if l % 2 == 0:
            b_old = F(1 << (l // 2), 1)
        else:
            s = isqrt((1 << l) * (10 ** 12))
            check(s * s <= (1 << l) * (10 ** 12), ("sqrt_lb", l))
            b_old = F(s, 10 ** 6)
        beta[l] = max(b_old, 1 + best_lb)
    return beta


def T_exact(hist, beta):
    tot = F(0, 1)
    for t, c in hist.items():
        if not t:
            continue
        p = F(1, 1)
        for l in t:
            p *= beta[l]
        tot += F(c, 1) / (p - 1)
    return tot


def grid_hist_exact(m):
    cs = symmetric_classes(m)
    hist = Counter()
    for p, vp in cs:
        cp = Counter(p)
        for q, vq in cs:
            cq = Counter(q)
            cyc = []
            for a, ca in cp.items():
                for b, cb in cq.items():
                    L = a * b // gcd(a, b)
                    if L > 1:
                        cyc.extend([L] * (ca * cb * gcd(a, b)))
            cyc.sort()
            hist[tuple(cyc)] += vp * vq
    fm = factorial(m)
    for p, vp in cs:
        u = canon(p)
        perm = [u[y] * m + x for x in range(m) for y in range(m)]
        cyc = tuple(l for l in parts_of(perm) if l > 1)
        hist[cyc] += vp * fm
    check(sum(hist.values()) == (factorial(m) ** 2) * 2, ("grid order", m))
    return hist


def decode_hist(pairs):
    return Counter({tuple(k): v for k, v in pairs})


def main():
    t0 = time.time()
    bundle = json.loads(gzip.decompress((HERE / "primgrp_ge33_and_mid_data.json.gz").read_bytes()))
    beta = build_certified_beta(136, M=400)

    # 1. Precompute grid and matrix ambient supergroups
    grid_vals = {}
    for m in (7, 8, 9, 10, 11):
        val = T_exact(grid_hist_exact(m), beta)
        check(val <= 1, ("grid ambient", m, float(val)))
        grid_vals[m] = val
    mat_vals = {}
    for spec_s, pairs in bundle["mat_hists"].items():
        h = decode_hist(pairs)
        val = T_exact(h, beta)
        check(val <= 1, ("matrix ambient", spec_s, float(val)))
        mat_vals[spec_s] = (sum(h.values()), val)

    # 2. Verify all 2,845 non-giant primitive groups in 33 <= n <= 531
    ge33 = bundle["ge33_rows"]
    check(len(ge33) == 2845, ("ge33 count", len(ge33)))
    short_cnt = 0
    hist_cnt = 0
    max_t_ge33 = F(0, 1)
    for n, i, o, tag, name, desc, rank, tr, r, expected_method in ge33:
        m = shortcut_verify(n, o, tag, desc, rank, tr, r)
        if m:
            short_cnt += 1
        else:
            spec = bundle["rem_hists"][f"{n}_{i}"]
            kind = spec[0]
            if kind == "hist":
                h = decode_hist(spec[1])
                check(sum(h.values()) == o, ("hist order", n, i))
                val = T_exact(h, beta)
            elif kind == "sets":
                h = subset_hist(spec[1], spec[2], spec[3])
                check(sum(h.values()) == o, ("sets order", n, i))
                val = T_exact(h, beta)
            elif kind == "grid":
                mg = spec[1]
                check(mg * mg == n and ((factorial(mg) ** 2) * 2) % o == 0, ("grid div", n, i))
                val = grid_vals[mg]
            elif kind == "mat":
                amb_ord, val = mat_vals[spec[1]]
                check(amb_ord % o == 0, ("mat div", n, i))
            else:
                raise RuntimeError(("unknown kind", kind))
            check(val <= 1, ("ge33 T_exact fail", n, i, name, float(val)))
            if val > max_t_ge33:
                max_t_ge33 = val
            hist_cnt += 1
    check(short_cnt + hist_cnt == 2845, "ge33 partition")

    # 3. Verify 36 of the 52 non-solvable non-giant primitive groups in 18 <= n <= 32 via T_exact <= 1
    mid36 = bundle["mid36"]
    check(len(mid36) == 36, ("mid36 count", len(mid36)))
    max_t_mid = F(0, 1)
    for g in mid36:
        h = decode_hist(g["hist"])
        check(sum(h.values()) == g["order"], ("mid36 order", g["n"], g["id"]))
        val = T_exact(h, beta)
        check(val <= 1, ("mid36 T_exact fail", g["n"], g["id"], g["name"], float(val)))
        if val > max_t_mid:
            max_t_mid = val

    # 4. Reconcile complete 1 <= n <= 32 GAP PrimGrp census (188 non-giant groups)
    prim_1_32 = bundle["prim_1_32"]
    check(len(prim_1_32) == 188, ("prim_1_32 count", len(prim_1_32)))
    check(min(g["n"] for g in prim_1_32) == 5, "no non-giant primitive group for n <= 4")
    solv = [g for g in prim_1_32 if g["solvable"]]
    le7_nonsolv = [g for g in prim_1_32 if (not g["solvable"]) and g["n"] <= 7]
    census54 = json.loads((HERE / "census_54.json").read_text())
    s54_keys = {(g["n"], g["gap_id"]) for g in census54}
    mid36_keys = {(g["n"], g["id"]) for g in mid36}
    le7_keys = {(g["n"], g["id"]) for g in le7_nonsolv}
    solv_keys = {(g["n"], g["id"]) for g in solv}
    all_keys = {(g["n"], g["id"]) for g in prim_1_32}
    check(len(solv_keys) == 95 and len(le7_keys) == 3 and len(mid36_keys) == 36 and len(s54_keys) == 54,
          "exact 1..32 census counts")
    check(len(solv_keys | le7_keys | mid36_keys | s54_keys) == 188, "disjoint union 188")
    check((solv_keys | le7_keys | mid36_keys | s54_keys) == all_keys, "exact equality of 1..32 census")
    check(le7_keys == {(6, 1), (6, 2), (7, 5)}, "exact n<=7 non-solvable non-giant primitive groups")

    print("GE33 (33 <= n <= 531): 2845/2845 certified (%d shortcuts, %d exact T_exact <= 1; max T = %.6f)"
          % (short_cnt, hist_cnt, float(max_t_ge33)))
    print("MID36 (18 <= n <= 32): 36/36 certified via exact T_exact <= 1 (max T = %.6f)"
          % float(max_t_mid))
    print("CENSUS (1 <= n <= 32): 188/188 reconciled = 95 solvable + 3 (n<=7) + 36 (T_exact<=1) + 54 (dedicated certs)")
    print("PASS cert_ge33_and_mid")


if __name__ == "__main__":
    main()
