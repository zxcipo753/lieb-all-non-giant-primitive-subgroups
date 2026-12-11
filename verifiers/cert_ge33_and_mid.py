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


def poly_norm(a, q):
    a = [c % q for c in a]
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def poly_mul(a, b, q):
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % q
    return poly_norm(res, q)


def poly_mod(a, b, q):
    a = list(a)
    db = len(b) - 1
    inv_lc = pow(b[-1], -1, q)
    while len(a) - 1 >= db and a:
        if a[-1] != 0:
            coef = (a[-1] * inv_lc) % q
            shift = len(a) - len(b)
            for i in range(len(b)):
                a[shift + i] = (a[shift + i] - coef * b[i]) % q
        a.pop()
    return poly_norm(a, q)


def poly_gcd(a, b, q):
    while b:
        a, b = b, poly_mod(a, b, q)
    if a:
        inv_lc = pow(a[-1], -1, q)
        a = tuple((c * inv_lc) % q for c in a)
    return a


def poly_powmod(base, exp, mod, q):
    res = (1,)
    bb = poly_mod(base, mod, q)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, bb, q), mod, q)
        bb = poly_mod(poly_mul(bb, bb, q), mod, q)
        exp >>= 1
    return res


def is_irreducible(f, q):
    d = len(f) - 1
    if d <= 0:
        return False
    if d == 1:
        return True
    x = (0, 1)
    if poly_powmod(x, q ** d, f, q) != poly_mod(x, f, q):
        return False
    for r in range(2, d + 1):
        if d % r == 0 and all(r % k for k in range(2, r)):
            g = list(poly_powmod(x, q ** (d // r), f, q))
            if len(g) < 2:
                g.extend([0] * (2 - len(g)))
            g[1] = (g[1] - 1) % q
            if len(poly_gcd(poly_norm(g, q), f, q)) > 1:
                return False
    return True


def monic_irreducibles(q, max_deg):
    res = []
    for d in range(1, max_deg + 1):
        for coeffs in product(range(q), repeat=d):
            if coeffs[0] == 0:
                continue
            f = coeffs + (1,)
            if is_irreducible(f, q):
                res.append(f)
    return res


def poly_pow(f, e, q):
    res = (1,)
    for _ in range(e):
        res = poly_mul(res, f, q)
    return res


def poly_order_and_neg(f, q):
    cur = poly_mod((0, 1), f, q)
    k = 1
    neg_k = None
    neg_one = (q - 1,)
    while cur != (1,):
        if cur == neg_one and neg_k is None:
            neg_k = k
        cur = poly_mod((0,) + cur, f, q)
        k += 1
    return k, (neg_k is not None and 2 * neg_k == k)


def centralizer_size_block(q, deg, part):
    qq = q ** deg
    m = Counter(part)
    res = 1
    for i, mi in m.items():
        si = sum(min(i, x) for x in part)
        for k in range(1, mi + 1):
            res *= (qq ** si - qq ** (si - k))
    return res


def gl_order(d, q):
    res = 1
    for i in range(d):
        res *= (q ** d - q ** i)
    return res


def cycle_mul_counts(c1, c2):
    out = Counter()
    for l1, n1 in c1.items():
        for l2, n2 in c2.items():
            g = gcd(l1, l2)
            out[l1 * l2 // g] += n1 * n2 * g
    return out


def block_vec_cycles(f, e, q):
    d = len(f) - 1
    out = Counter({1: 1})
    for k in range(1, e + 1):
        cnt = q ** (k * d) - q ** ((k - 1) * d)
        per, _ = poly_order_and_neg(poly_pow(f, k, q), q)
        check(cnt % per == 0, ("vec_cycles div", f, k, per))
        out[per] += cnt // per
    return out


def block_proj_states(f, e, q):
    d = len(f) - 1
    out = Counter({(1, 0): 1})
    for k in range(1, e + 1):
        cnt = q ** (k * d) - q ** ((k - 1) * d)
        per, has_neg = poly_order_and_neg(poly_pow(f, k, q), q)
        tag = ((per & -per).bit_length() - 1) if has_neg else -1
        out[(per, tag)] += cnt
    return out


def proj_state_mul(s1, s2):
    out = Counter()
    for (p1, t1), c1 in s1.items():
        for (p2, t2), c2 in s2.items():
            np = p1 * p2 // gcd(p1, p2)
            if t1 == 0:
                nt = t2
            elif t2 == 0:
                nt = t1
            elif t1 == t2 and t1 > 0:
                nt = t1
            else:
                nt = -1
            out[(np, nt)] += c1 * c2
    return out


def build_matrix_hist(d, q, mode):
    irreds = monic_irreducibles(q, d)
    gl_ord = gl_order(d, q)
    hist = Counter()
    total_gl = 0
    f_one = ((q - 1) % q, 1)

    def rec(idx, rem_d, cur_cent, cur_state, det_const, eig1_part):
        nonlocal total_gl
        if rem_d == 0:
            if mode == "PSL_proj" and det_const % q != 1:
                return
            check(gl_ord % cur_cent == 0, ("gl_ord div", d, q))
            cls_size = gl_ord // cur_cent
            total_gl += cls_size
            if mode == "GL_vec":
                cyc = []
                for l, c in sorted(cur_state.items()):
                    if l > 1:
                        cyc.extend([l] * c)
                hist[tuple(cyc)] += cls_size
            elif mode == "AGL":
                other_mult = q ** (d - sum(eig1_part))

                def rec_b(bi, mult_b, cyc_b):
                    if bi == len(eig1_part):
                        cyc = []
                        for l, c in sorted(cyc_b.items()):
                            if l > 1:
                                cyc.extend([l] * c)
                        hist[tuple(cyc)] += cls_size * mult_b
                        return
                    pj = eig1_part[bi]
                    rec_b(bi + 1, mult_b * (q ** (pj - 1)), cycle_mul_counts(cyc_b, block_vec_cycles(f_one, pj, q)))
                    per_shift, _ = poly_order_and_neg(poly_pow(f_one, pj + 1, q), q)
                    shift_cyc = Counter({per_shift: (q ** pj) // per_shift})
                    rec_b(bi + 1, mult_b * (q - 1) * (q ** (pj - 1)), cycle_mul_counts(cyc_b, shift_cyc))

                rec_b(0, other_mult, cur_state)
            elif mode == "PSL_proj":
                line_cyc = Counter()
                for (per, tag), cnt in cur_state.items():
                    if tag == 0:
                        continue
                    if tag > 0:
                        check(cnt % per == 0, ("proj half div", per, cnt))
                        line_cyc[per // 2] += cnt // per
                    else:
                        check(cnt % (2 * per) == 0, ("proj full div", per, cnt))
                        line_cyc[per] += cnt // (2 * per)
                cyc = []
                for l, c in sorted(line_cyc.items()):
                    if l > 1:
                        cyc.extend([l] * c)
                hist[tuple(cyc)] += cls_size
            return

        if idx >= len(irreds):
            return
        f = irreds[idx]
        df = len(f) - 1
        rec(idx + 1, rem_d, cur_cent, cur_state, det_const, eig1_part)
        max_m = rem_d // df
        det_f = (((-1) ** df) * f[0]) % q
        for m in range(1, max_m + 1):
            det_next = (det_const * pow(det_f, m, q)) % q
            for part in partitions(m):
                csize = centralizer_size_block(q, df, part)
                nstate = cur_state
                if mode == "PSL_proj":
                    for e in part:
                        nstate = proj_state_mul(nstate, block_proj_states(f, e, q))
                    neig1 = eig1_part
                elif mode == "AGL" and f == f_one:
                    neig1 = part
                else:
                    for e in part:
                        nstate = cycle_mul_counts(nstate, block_vec_cycles(f, e, q))
                    neig1 = eig1_part
                rec(idx + 1, rem_d - m * df, cur_cent * csize, nstate, det_next, neig1)

    init_state = Counter({(1, 0): 1}) if mode == "PSL_proj" else Counter({1: 1})
    rec(0, d, 1, init_state, 1, ())
    expected_gl = gl_ord // (q - 1) if mode == "PSL_proj" else gl_ord
    check(total_gl == expected_gl, ("total_gl mismatch", mode, d, q, total_gl, expected_gl))
    return hist


def build_expected_gap_manifest(bundle):
    def gap_list(seq):
        return "[" + ",".join(str(x) for x in seq) + "]"

    def gap_hist(pairs):
        norm = {}
        for cyc, mult in pairs:
            k = tuple(sorted(cyc))
            norm[k] = norm.get(k, 0) + mult
        items = sorted(norm.items())
        return "[" + ",".join("[" + gap_list(k) + "," + str(v) + "]" for k, v in items) + "]"

    lines = [
        "# Auto-generated deterministic manifest tied byte-for-byte to primgrp_ge33_and_mid_data.json.gz",
        "# Verified identically by verifiers/cert_ge33_and_mid.py.",
    ]
    p132 = sorted((g["n"], g["id"], g["order"], "true" if g["solvable"] else "false") for g in bundle["prim_1_32"])
    lines.append("EXP_PRIM_1_32 := [")
    lines.append(",\n".join(f"[{n},{i},{o},{s}]" for n, i, o, s in p132))
    lines.append("];;")

    ge33_out = []
    proj16 = []
    sets56 = []
    grid75 = []
    hist77 = []
    mat7 = []
    for row in sorted(bundle["ge33_rows"], key=lambda x: (x[0], x[1])):
        n, i, o, tag, name, desc, rank, tr, r, exp_m = row
        m = shortcut_verify(n, o, tag, desc, rank, tr, r)
        is_aff = "true" if tag in ("Prime", "1") else "false"
        check_mom = "true" if m == "fixed-point moments" else "false"
        ge33_out.append(f"[{n},{i},{o},{is_aff},{check_mom},{rank},{tr}]")
        if m and tag not in ("Prime", "1", "sets", "subspaces") and desc:
            if not shortcut_verify(n, o, tag, None, rank, tr, r):
                mu_p = projective_motion(n, desc)
                proj16.append((n, i, o, desc[1], desc[2], mu_p))
        if m in ("subset support", "subset index"):
            sets56.append((n, i, o, desc[1][1], desc[2], desc[1][0] == "Alt"))
        if m == "product index":
            grid75.append((n, i))
        if not m:
            spec = bundle["rem_hists"][f"{n}_{i}"]
            if spec[0] == "hist":
                hist77.append((n, i, spec[1]))
            elif spec[0] == "sets":
                sets56.append((n, i, o, spec[1], spec[2], bool(spec[3])))
            elif spec[0] == "grid":
                grid75.append((n, i))
            elif spec[0] == "mat":
                mat7.append((n, i, o, spec[1]))

    lines.append("EXP_GE33 := [")
    lines.append(",\n".join(ge33_out))
    lines.append("];;")
    lines.append("EXP_PROJ_16 := [")
    lines.append(",\n".join(f"[{n},{i},{o},{d},{q},{mu}]" for n, i, o, d, q, mu in proj16))
    lines.append("];;")
    lines.append("EXP_SETS_56 := [")
    lines.append(",\n".join(f"[{n},{i},{o},{m},{k},{'true' if alt else 'false'}]" for n, i, o, m, k, alt in sets56))
    lines.append("];;")
    lines.append("EXP_GRID_75 := [")
    lines.append(",\n".join(f"[{n},{i}]" for n, i in sorted(grid75)))
    lines.append("];;")
    lines.append("EXP_MAT_7 := [")
    lines.append(",\n".join(f'[{n},{i},{o},"{spec}"]' for n, i, o, spec in mat7))
    lines.append("];;")
    lines.append("EXP_HIST_GE33 := [")
    lines.append(",\n".join(f"[{n},{i},{gap_hist(pairs)}]" for n, i, pairs in hist77))
    lines.append("];;")
    mid36_sorted = sorted(bundle["mid36"], key=lambda x: (x["n"], x["id"]))
    lines.append("EXP_HIST_MID36 := [")
    lines.append(",\n".join(f'[{g["n"]},{g["id"]},{g["order"]},{gap_hist(g["hist"])}]' for g in mid36_sorted))
    lines.append("];;")
    return "\n".join(lines) + "\n"


def main():
    t0 = time.time()
    bundle = json.loads(gzip.decompress((HERE / "primgrp_ge33_and_mid_data.json.gz").read_bytes()))
    beta = build_certified_beta(136, M=400)

    # 1. Precompute grid and independently reconstructed matrix ambient supergroups
    grid_vals = {}
    for m in (7, 8, 9, 10, 11):
        val = T_exact(grid_hist_exact(m), beta)
        check(val < F(941, 1000), ("grid ambient", m, float(val)))
        grid_vals[m] = val
    mat_specs = {
        "GL_vec|6|2": (6, 2, "GL_vec"),
        "AGL|6|2": (6, 2, "AGL"),
        "GL_vec|7|2": (7, 2, "GL_vec"),
        "AGL|7|2": (7, 2, "AGL"),
        "AGL|4|3": (4, 3, "AGL"),
        "PSL_proj|5|3": (5, 3, "PSL_proj"),
    }
    check(set(bundle["mat_hists"].keys()) == set(mat_specs.keys()), "mat_hists key set")
    mat_vals = {}
    for spec_s, (d_m, q_m, mode_m) in mat_specs.items():
        h_rebuilt = build_matrix_hist(d_m, q_m, mode_m)
        h_stored = decode_hist(bundle["mat_hists"][spec_s])
        check(h_rebuilt == h_stored, ("matrix ambient histogram mismatch", spec_s))
        val = T_exact(h_rebuilt, beta)
        check(val < F(941, 1000), ("matrix ambient", spec_s, float(val)))
        mat_vals[spec_s] = (sum(h_rebuilt.values()), val)

    # 2. Verify all 2,845 non-giant primitive groups in 33 <= n <= 531
    ge33 = bundle["ge33_rows"]
    check(len(ge33) == 2845, ("ge33 count", len(ge33)))
    ge33_ids = {(r[0], r[1]) for r in ge33}
    check(len(ge33_ids) == 2845, ("ge33 unique IDs", len(ge33_ids)))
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
            check(val < F(941, 1000), ("ge33 T_exact fail", n, i, name, float(val)))
            if val > max_t_ge33:
                max_t_ge33 = val
            hist_cnt += 1
    check(short_cnt + hist_cnt == 2845, "ge33 partition")
    check(max_t_ge33 < F(941, 1000), ("ge33 strict bound", float(max_t_ge33)))

    # 3. Verify 36 of the 52 non-solvable non-giant primitive groups in 18 <= n <= 32 via T_exact < 978/1000
    mid36 = bundle["mid36"]
    check(len(mid36) == 36, ("mid36 count", len(mid36)))
    max_t_mid = F(0, 1)
    for g in mid36:
        h = decode_hist(g["hist"])
        check(sum(h.values()) == g["order"], ("mid36 order", g["n"], g["id"]))
        val = T_exact(h, beta)
        check(val < F(978, 1000), ("mid36 T_exact fail", g["n"], g["id"], g["name"], float(val)))
        if val > max_t_mid:
            max_t_mid = val
    check(max_t_mid < F(978, 1000), ("mid36 strict bound", float(max_t_mid)))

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
    check(len(all_keys) == 188, "unique 1..32 IDs")
    check(len(solv_keys) == 95 and len(le7_keys) == 3 and len(mid36_keys) == 36 and len(s54_keys) == 54,
          "exact 1..32 census counts")
    check(len(solv_keys | le7_keys | mid36_keys | s54_keys) == 188, "disjoint union 188")
    check((solv_keys | le7_keys | mid36_keys | s54_keys) == all_keys, "exact equality of 1..32 census")
    check(le7_keys == {(6, 1), (6, 2), (7, 5)}, "exact n<=7 non-solvable non-giant primitive groups")

    # 5. Enforce byte-for-byte identity with verifiers/replay_gap_manifest.g
    manifest_path = HERE / "replay_gap_manifest.g"
    expected_manifest = build_expected_gap_manifest(bundle)
    check(manifest_path.read_text(encoding="utf-8") == expected_manifest,
          "replay_gap_manifest.g out of sync with primgrp_ge33_and_mid_data.json.gz")

    print("GE33 (33 <= n <= 531): 2845/2845 unique certified (%d shortcuts, %d exact T_exact < 941/1000; 6/6 matrix ambient histograms independently rebuilt; max T = %.6f)"
          % (short_cnt, hist_cnt, float(max_t_ge33)))
    print("MID36 (18 <= n <= 32): 36/36 certified via exact T_exact < 978/1000 (max T = %.6f)"
          % float(max_t_mid))
    print("CENSUS (1 <= n <= 32): 188/188 reconciled = 95 solvable + 3 (n<=7) + 36 (T_exact<978/1000) + 54 (dedicated certs); GAP manifest byte-identical.")
    print("PASS cert_ge33_and_mid")


if __name__ == "__main__":
    main()
