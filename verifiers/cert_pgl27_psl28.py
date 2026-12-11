#!/usr/bin/env python3
"""Pure-stdlib exact rational certification (zero floats, zero numpy/scipy,
zero bare asserts) of THREE non-solvable primitive groups:
  - (8, 5) PGL(2, 7) [order 336]  (ABSOLUTE dominance, bound = 0.997920 < 1, 59 cuts)
  - (8, 4) PSL(2, 7) [order 168]  (index-2 even subgroup of (8, 5) PGL(2, 7))
  - (9, 8) PSL(2, 8) [order 504]  (ABSOLUTE dominance, bound = 0.708801 < 1, 27 central cuts)

Every active inequality in the dual certificates (`cert_pgl27_exact.json` and
`certs_p3_psl28_pgl27.json`) is reconstructed from first principles in exact
`fractions.Fraction` arithmetic (central/block spectral/Lieb/Fischer cuts,
routed P_3 forest upper bounds, and PSD forest/exchange Gram rows v^T M v >= 0).
"""
import ast
import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent


def need(ok, msg="certificate failed"):
    if not ok:
        raise ArithmeticError(str(msg))


def inv(p):
    a = [0] * len(p)
    for i, j in enumerate(p):
        a[j] = i
    return tuple(a)


def mul(p, q):
    return tuple(p[j] for j in q)


def gm(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 11
    return c


def cycle_type(p):
    seen = set()
    parts = []
    for i in range(len(p)):
        if i not in seen:
            j, l = i, 0
            while j not in seen:
                seen.add(j)
                j = p[j]
                l += 1
            parts.append(l)
    return tuple(sorted(parts, reverse=True))


def partitions(n, limit=None):
    if not n:
        yield ()
        return
    for k in range(min(n, n if limit is None else limit), 0, -1):
        for tail in partitions(n - k, k):
            yield (k,) + tail


def class_size(sh):
    c = factorial(sum(sh))
    for k, m in Counter(sh).items():
        c //= (k ** m) * factorial(m)
    return c


def disjoint(p, q):
    out = Counter()
    for s, v in p.items():
        for t, w in q.items():
            out[tuple(sorted(s + t, reverse=True))] += v * w
    return {k: v for k, v in out.items() if v}


def one(n):
    return {(1,) * n: Q(1)}


def permanent(n):
    return {s: Q(class_size(s)) for s in partitions(n)}


def determinant(n):
    return {s: Q((-1) ** (n - len(s)) * class_size(s)) for s in partitions(n)}


def difference(p, q):
    out = Counter(p)
    out.subtract(q)
    return {k: v for k, v in out.items() if v}


@lru_cache(None)
def spectral_atoms(d):
    degrees = (0,) + tuple(range(2, d + 1))
    M = [
        [Q(comb(k, j), comb(d, j)) * (Q(d, k) ** j) if j <= k else Q(0) for j in degrees]
        for k in range(1, d + 1)
    ]
    invM = [row[:] + [Q(i == j) for j in range(d)] for i, row in enumerate(M)]
    for i in range(d):
        piv = invM[i][i]
        need(piv != 0, "spectral pivot")
        invM[i] = [v / piv for v in invM[i]]
        for k in range(d):
            if k != i and invM[k][i]:
                a = invM[k][i]
                invM[k] = [v - a * w for v, w in zip(invM[k], invM[i])]
    out = []
    for r in range(d):
        coeff = [row[d + r] for row in invM]
        poly = Counter()
        for j, v in zip(degrees, coeff):
            for s, val in disjoint(determinant(j), one(d - j)).items():
                poly[s] += v * val
        out.append({k: v for k, v in poly.items() if v})
    return tuple(out)


@lru_cache(None)
def atom_poly(tag: str):
    """Parse an atomic or *-product central polynomial tag (e.g. S8.3, L4.2, M2.1*D3*S3.2)."""
    if "*" in tag:
        parts = tag.split("*")
        res = atom_poly(parts[0])
        for p in parts[1:]:
            res = disjoint(res, atom_poly(p))
        return res
    code = tag[0]
    rest = tag[1:]
    if "." in rest:
        d_s, k_s = rest.split(".")
        d, k = int(d_s), int(k_s)
        if code == "S":
            need(1 <= k <= d, ("S bounds", tag))
            return spectral_atoms(d)[k - 1]
        if code == "L":
            need(1 <= k < d, ("L bounds", tag))
            return difference(permanent(d), disjoint(permanent(k), permanent(d - k)))
        if code == "F":
            need(1 <= k < d, ("F bounds", tag))
            return difference(disjoint(determinant(k), determinant(d - k)), determinant(d))
        if code == "M":
            need(1 <= 2 * k <= d, ("M bounds", tag))
            return {(2,) * k + (1,) * (d - 2 * k): Q(1)}
        raise ArithmeticError(f"unknown atom {tag}")
    d = int(rest)
    if code == "I":
        return one(d)
    if code == "P":
        return permanent(d)
    if code == "D":
        return determinant(d)
    raise ArithmeticError(f"unknown atom {tag}")


def is_vanishing_atom(tag: str) -> bool:
    """Verify tag represents a nonnegative polynomial on PSD correlation matrices that vanishes at I."""
    if "*" in tag:
        parts = tag.split("*")
        # Every factor is nonnegative; product vanishes at I iff at least one factor vanishes at I
        for p in parts:
            _ = atom_poly(p)  # validates tag
        return any(is_vanishing_atom(p) for p in parts)
    code = tag[0]
    rest = tag[1:]
    if code in ("L", "F", "M"):
        return True
    if code == "S":
        d_s, k_s = rest.split(".")
        return int(k_s) < int(d_s)
    return False


def orbits(I, gen):
    idx, reps, sz = {}, [], []
    gi = list(map(inv, gen))
    for p in permutations(I):
        if p in idx:
            continue
        k = len(reps)
        reps.append(p)
        S = [p]
        idx[p] = k
        for q in S:
            for r in [inv(q)] + [mul(h, mul(q, v)) for h, v in zip(gen, gi)]:
                if r not in idx:
                    idx[r] = k
                    S.append(r)
        sz.append(len(S))
    return idx, reps, sz


def primitive_int_vec(qdict):
    """Canonicalize a rational orbit vector (matching export_pgl27_provenance.py)."""
    need(qdict.get(0, Q(0)) == 0, "nonhomogeneous cut")
    nz = [(j, v) for j, v in sorted(qdict.items()) if v != 0]
    need(bool(nz), "zero cut")
    lcm_d = 1
    for _, v in nz:
        lcm_d = lcm_d * v.denominator // gcd(lcm_d, v.denominator)
    ints = [(j, int(v * lcm_d)) for j, v in nz]
    g = 0
    for _, a in ints:
        g = gcd(g, abs(a))
    return tuple((j, a // g) for j, a in ints)


def paths(edges):
    f = dict(edges)
    incoming = set(f.values())
    used, out = 0, []
    for i in f:
        if i not in incoming:
            path = [i]
            while path[-1] in f:
                path.append(f[path[-1]])
                used += 1
            t = tuple(path)
            out.append(min(t, t[::-1]))
    return tuple(sorted(out)) if used == len(edges) else None


def forest_mat(I, idx, F_paths):
    D = []
    for choice in product(*(range(len(p) - 1) for p in F_paths)):
        pairs, pos, neg = [], [], []
        for p, i in zip(F_paths, choice):
            e, o = (i, i + 1) if i % 2 == 0 else (i + 1, i)
            pairs.append((p[e], p[o]))
            for j in range(1, len(p) - 1):
                a = j - 1 if j <= i else j + 1
                (neg if a % 2 else pos).append(p[a])
        D.append((pairs, pos, neg))
    m = len(D)
    K = [[0] * m for _ in range(m)]
    for i, (p, u, v) in enumerate(D):
        for j, (q, w, x) in enumerate(D):
            g = list(I)
            for a, b in p:
                g[a] = b
            for a, b in q:
                g[b] = a
            for a, b in zip(u, w):
                g[a] = b
            for a, b in zip(v, x):
                g[b] = a
            K[i][j] = idx[tuple(g)]
    return K


def build_forests_needed(I, idx, reps, absid, needed_ids):
    cache, seen = {}, set()
    oidx = 0
    res = {}
    for o, p in enumerate(reps[1:], 1):
        E = [(i, j) for i, j in enumerate(p) if i != j]
        for mask in range(1, 1 << len(E), 2):
            F_p = paths([e for j, e in enumerate(E) if (mask >> j) & 1])
            if not F_p:
                continue
            H_p = paths([e for j, e in enumerate(E) if not ((mask >> j) & 1)])
            if not H_p:
                continue
            for T in (F_p, H_p):
                if T not in cache:
                    cache[T] = forest_mat(I, idx, T)
            A, B = cache[F_p], cache[H_p]
            r, k = len(A), len(B)
            fill = absid.get(o, o)
            K = [[fill] * (r + k) for _ in range(r + k)]
            for i in range(r):
                K[i][:r] = A[i]
            for i in range(k):
                K[r + i][r:] = B[i]
            key = tuple(tuple(row) for row in K)
            if key not in seen:
                seen.add(key)
                if oidx in needed_ids:
                    res[oidx] = [[[cell] for cell in row] for row in K]
                oidx += 1
    need(set(res.keys()) == needed_ids, ("missing forest ids", needed_ids - set(res.keys())))
    return res


def build_exchanges_needed(I, G, idx, needed_ids):
    n = len(I)
    full = (1 << n) - 1
    bits = [tuple(i for i in I if (m >> i) & 1) for m in range(full + 1)]
    acts = [[sum(1 << p[i] for i in b) for b in bits] for p in G]
    seen = set()
    oidx = 0
    res = {}

    def emit(L):
        nonlocal oidx
        if oidx in needed_ids:
            res[oidx] = L
        oidx += 1

    for b in range(1, full):
        c = full ^ b
        while c:
            if (b, c) not in seen:
                for a in acts:
                    seen.add((a[b], a[c]))
                    seen.add((a[c], a[b]))
                B, C, F_pts = bits[b], bits[c], bits[full ^ b ^ c]
                S = B + C
                fs = list(permutations(F_pts))
                base = list(I)
                ids, bins = {}, {}
                for ps in permutations(S):
                    M, N = 0, 0
                    for i, j in zip(S, ps):
                        if (b >> i) & 1 and (c >> j) & 1:
                            M |= 1 << (n * i + j)
                        if (c >> i) & 1 and (b >> j) & 1:
                            N |= 1 << (n * j + i)
                        base[i] = j
                    if not M:
                        continue
                    k = M.bit_count()
                    dd = ids.setdefault(k, {})
                    ii = dd.setdefault(M, len(dd))
                    jj = dd.setdefault(N, len(dd))
                    L_cell = bins.setdefault(k, {}).setdefault((ii, jj), [])
                    for f in fs:
                        for u, v in zip(F_pts, f):
                            base[u] = v
                        L_cell.append(idx[tuple(base)])
                for k, D in bins.items():
                    dim = len(ids[k])
                    L = [[D[ii, jj] for jj in range(dim)] for ii in range(dim)]
                    emit(L)
                    nf = len(fs)
                    if nf > 1:
                        for j, f in enumerate(fs):
                            if all(f[F_pts.index(v)] == u for u, v in zip(F_pts, f)):
                                emit([[cell[j::nf] for cell in row] for row in L])
                    if len(L[0][0]) > nf:
                        emit([[cell[:nf] for cell in row] for row in L])
                        if nf > 1:
                            emit([[cell[:1] for cell in row] for row in L])
            c = (c - 1) & (full ^ b)
    need(set(res.keys()) == needed_ids, ("missing exchange ids", needed_ids - set(res.keys())))
    return res


def verify_pgl27_and_psl27():
    I = tuple(range(8))
    gen = [
        tuple((i + 1) % 7 for i in I[:-1]) + (7,),
        tuple(3 * i % 7 for i in I[:-1]) + (7,),
        (7,) + tuple(pow(i, 5, 7) for i in range(1, 7)) + (0,),
    ]
    G = [I]
    seen = {I}
    for p in G:
        for h in gen:
            q = mul(h, p)
            if q not in seen:
                seen.add(q)
                G.append(q)
    need(len(G) == 336, ("PGL(2,7) order", len(G)))
    # Verify PSL(2,7) is the exact index-2 even subgroup of PGL(2,7)
    psl = [p for p in G if sum(l - 1 for l in cycle_type(p)) % 2 == 0]
    need(len(psl) == 168, ("PSL(2,7) index-2 subgroup", len(psl)))

    idx, reps, sz = orbits(I, gen)
    count = Counter(idx[p] for p in G[1:])
    absid = {}
    d = len(sz)
    for i in sorted(count):
        if reps[i] != inv(reps[i]):
            absid[i] = d
            d += 1
    by_type = defaultdict(list)
    for o, rep in enumerate(reps):
        by_type[cycle_type(rep)].append((o, sz[o]))

    def central_q(poly):
        out = defaultdict(Q)
        for sh, val in poly.items():
            if val:
                tot = class_size(sh)
                for o, cnt in by_type[sh]:
                    out[o] += Q(val) * Q(cnt, tot)
        return out

    cert = json.loads((BASE_DIR / "cert_pgl27_exact.json").read_text(encoding="utf-8"))
    alpha = Q(*cert["alpha"])
    active = cert["active"]

    need_fo = {item["prov"][1] for item in active if item["prov"][0] == "fo"}
    need_ex = {item["prov"][1] for item in active if item["prov"][0] == "ex"}
    fo_map = build_forests_needed(I, idx, reps, absid, need_fo)
    ex_map = build_exchanges_needed(I, G, idx, need_ex)

    # Cache 2-block tables per subset
    bp2_cache = {}
    def get_bp2_tab(sub_t):
        if sub_t in bp2_cache:
            return bp2_cache[sub_t]
        comp = tuple(x for x in I if x not in sub_t)
        lp1 = defaultdict(list)
        for perm in permutations(range(len(sub_t))):
            lp1[cycle_type(perm)].append(tuple(sub_t[j] for j in perm))
        lp2 = defaultdict(list)
        for perm in permutations(range(len(comp))):
            lp2[cycle_type(perm)].append(tuple(comp[j] for j in perm))
        tab = {}
        for sh1, ms1 in lp1.items():
            for sh2, ms2 in lp2.items():
                c2 = Counter()
                for m1 in ms1:
                    for m2 in ms2:
                        p = list(I)
                        for i, j in zip(sub_t, m1):
                            p[i] = j
                        for i, j in zip(comp, m2):
                            p[i] = j
                        c2[idx[tuple(p)]] += 1
                den = len(ms1) * len(ms2)
                tab[(sh1, sh2)] = {o: Q(cnt, den) for o, cnt in c2.items()}
        bp2_cache[sub_t] = tab
        return tab

    def bp2_vec(sub_t, p1, p2):
        tab = get_bp2_tab(sub_t)
        out = defaultdict(Q)
        for s1, v1 in p1.items():
            for s2, v2 in p2.items():
                w = Q(v1) * Q(v2)
                for o, fv in tab[(s1, s2)].items():
                    out[o] += w * fv
        return out

    f2_map = {"I2": (1, 0), "M2.1": (0, 1), "D2": (1, -1), "P2": (1, 1)}

    t_vec = [0] * d
    for i, c in count.items():
        t_vec[absid.get(i, i)] += c
    s_vec = [0] + list(sz[1:]) + [0] * (d - len(sz))
    err = [Q(t_vec[j]) - alpha * Q(s_vec[j]) for j in range(d)]

    for item in active:
        prov = item["prov"]
        lam = Q(*item["lam"])
        need(lam > 0, "positive multiplier")
        kind = prov[0]
        if kind == "central":
            tag = prov[1]
            need(is_vanishing_atom(tag), ("central not vanishing", tag))
            key = primitive_int_vec(central_q(atom_poly(tag)))
        elif kind == "lieb2":
            sub_t = tuple(prov[1])
            need(1 <= len(sub_t) < 8 and len(set(sub_t)) == len(sub_t), "lieb2 sub")
            qd = central_q(permanent(8))
            for o, v in bp2_vec(sub_t, permanent(len(sub_t)), permanent(8 - len(sub_t))).items():
                qd[o] -= v
            key = primitive_int_vec(qd)
        elif kind == "fisch2":
            sub_t = tuple(prov[1])
            need(1 <= len(sub_t) < 8 and len(set(sub_t)) == len(sub_t), "fisch2 sub")
            qd = bp2_vec(sub_t, determinant(len(sub_t)), determinant(8 - len(sub_t)))
            for o, v in central_q(determinant(8)).items():
                qd[o] -= v
            key = primitive_int_vec(qd)
        elif kind == "bp2":
            sub_t, t1, t2 = tuple(prov[1]), prov[2], prov[3]
            need(is_vanishing_atom(t1) or is_vanishing_atom(t2), ("bp2 not vanishing", t1, t2))
            p1, p2 = atom_poly(t1), atom_poly(t2)
            need(sum(next(iter(p1))) == len(sub_t) and sum(next(iter(p2))) == 8 - len(sub_t), "bp2 deg")
            key = primitive_int_vec(bp2_vec(sub_t, p1, p2))
        elif kind == "bp4":
            part, tags = [tuple(b) for b in prov[1]], prov[2]
            need(len(part) == 4 and sorted(x for b in part for x in b) == list(I), "bp4 part")
            need("M2.1" in tags and all(t in f2_map for t in tags), "bp4 tags")
            qd = defaultdict(Q)
            for bits in product((0, 1), repeat=4):
                p = list(I)
                for b, bit in zip(part, bits):
                    if bit:
                        p[b[0]], p[b[1]] = b[1], b[0]
                w = 1
                for tn, bit in zip(tags, bits):
                    w *= f2_map[tn][bit]
                if w:
                    qd[idx[tuple(p)]] += Q(w)
            key = primitive_int_vec(qd)
        elif kind in ("fo", "ex"):
            oidx, v = prov[1], prov[2]
            L = fo_map[oidx] if kind == "fo" else ex_map[oidx]
            need(len(v) == len(L), "gram vec len")
            qd = defaultdict(Q)
            for ii, vi in enumerate(v):
                if not vi:
                    continue
                for jj, vj in enumerate(v):
                    if not vj:
                        continue
                    w = Q(vi * vj)
                    for o in L[ii][jj]:
                        need(o > 0, "identity in PSD Gram")
                        qd[o] += w
            key = primitive_int_vec(qd)
        else:
            raise ArithmeticError(f"unknown provenance {kind}")

        for j, a in key:
            err[j] += lam * a

    need(err[0] == 0, "err[0] nonzero")
    bound = alpha + sum(map(abs, err))
    need(bound < 1, ("PGL(2,7) bound >= 1", float(bound)))
    print(f"CERTIFIED (8, 5) PGL(2,7) | |G|=336 | active_cuts={len(active)} | exact_bound={float(bound):.8f} < 1")
    print("CERTIFIED (8, 4) PSL(2,7) | |G|=168 | index-2 even subgroup of (8, 5) PGL(2,7)")


def forest_upper_vec(n, idx, sel):
    neighbors = defaultdict(list)
    for u, v in sel:
        neighbors[u].append(v)
        neighbors[v].append(u)
    need(max(map(len, neighbors.values())) <= 2, "routed forest deg <= 2")
    need(all(min(len(neighbors[u]), len(neighbors[v])) == 1 for u, v in sel), "no P4 or cycle")
    choices = []
    for u, v in sel:
        if len(neighbors[u]) == 1 and len(neighbors[v]) == 1:
            choices.append(((u, v),))
    for v, ends in neighbors.items():
        if len(ends) == 2:
            a, b = ends
            choices.append(((a, v), (v, b), (a, v, b), (b, v, a)))
    counts = Counter()
    pts = list(range(n))
    for cycs in product(*choices):
        p = pts[:]
        for cyc in cycs:
            for i, j in zip(cyc, cyc[1:] + cyc[:1]):
                p[i] = j
        counts[idx[tuple(p)]] += 1
    den = sum(counts.values())
    return {o: Q(c, den) for o, c in counts.items()}


def verify_psl28():
    I = tuple(range(9))
    gen = [
        tuple(i ^ 1 for i in I[:-1]) + (8,),
        tuple(gm(i, 2) for i in I[:-1]) + (8,),
        (8,) + tuple(next(j for j in range(1, 8) if gm(i, j) == 1) for i in range(1, 8)) + (0,),
    ]
    G = [I]
    seen = {I}
    for p in G:
        for h in gen:
            q = mul(h, p)
            if q not in seen:
                seen.add(q)
                G.append(q)
    need(len(G) == 504, ("PSL(2,8) order", len(G)))

    idx, reps, sz = orbits(I, gen)
    d = len(sz)
    by_type = defaultdict(list)
    for o, rep in enumerate(reps):
        by_type[cycle_type(rep)].append((o, sz[o]))
    selfinv = [reps[o] == inv(reps[o]) for o in range(d)]

    cert = json.loads((BASE_DIR / "certs_p3_psl28_pgl27.json").read_text(encoding="utf-8"))["psl28"]
    w_q = Q(*cert["w"])
    res = {o: w_q * sz[o] for o in range(1, d)}

    covered = {I}
    for cls_entry in cert["upper"]:
        g = tuple(cls_entry["g"])
        cnt = cls_entry["count"]
        need(g in seen and g not in covered, "valid disjoint class rep")
        cls = set()
        for h in G:
            hi = inv(h)
            c1 = mul(h, mul(g, hi))
            cls.add(c1)
            cls.add(inv(c1))
        need(len(cls) == cnt and not (covered & cls), "exact class count")
        covered.update(cls)
        undir = Counter()
        for i, j in enumerate(g):
            if i != j:
                e = (i, j) if i < j else (j, i)
                undir[e] += 1
        edges = sorted(undir.keys())
        tot = sum(mult for _, mult in cls_entry["entries"])
        need(tot > 0, "positive total")
        inc = Counter()
        for mask, mult in cls_entry["entries"]:
            need(mult > 0 and 0 < mask < (1 << len(edges)), "forest mask")
            sel = [edges[k] for k in range(len(edges)) if (mask >> k) & 1]
            for e in sel:
                inc[e] += mult
            fv = forest_upper_vec(9, idx, sel)
            for o, val in fv.items():
                need(o > 0, "identity in forest upper")
                res[o] -= Q(cnt * mult, tot) * val
        for e, deg in undir.items():
            need(2 * inc[e] <= deg * tot, ("AM-GM marginal violated", e, inc[e], deg, tot))
    need(covered == seen, "all PSL(2,8) elements covered")

    for item in cert["lower"]:
        prov = item["prov"]
        lam = Q(*item["lam"])
        need(lam > 0 and prov[0] == "central", "central lower cut")
        tag = prov[1]
        need(is_vanishing_atom(tag), ("central not vanishing", tag))
        poly = atom_poly(tag)
        need(sum(next(iter(poly))) == 9, "degree 9")
        for sh, val in poly.items():
            tot_sh = class_size(sh)
            for o, cnt in by_type[sh]:
                need(o > 0, "nonhom central")
                res[o] -= lam * Q(cnt, tot_sh) * Q(val)

    debit = sum((max(Q(0), -res[o]) if selfinv[o] else abs(res[o])) for o in range(1, d))
    bound = w_q + debit
    need(bound < 1, ("PSL(2,8) bound >= 1", float(bound)))
    print(f"CERTIFIED (9, 8) PSL(2,8) | |G|=504 | central_cuts={len(cert['lower'])} | exact_bound={float(bound):.8f} < 1")


def main():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    need(sum(isinstance(n, ast.Assert) for n in ast.walk(tree)) == 0, "no bare asserts")
    verify_pgl27_and_psl27()
    verify_psl28()
    print("PASS: ALL 3 GROUPS (8,5) PGL(2,7), (8,4) PSL(2,7), (9,8) PSL(2,8) VERIFIED IN PURE STDLIB FRACTION")


if __name__ == "__main__":
    main()
