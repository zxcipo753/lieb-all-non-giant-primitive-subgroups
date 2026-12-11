from fractions import Fraction as Q
from collections import Counter


def need(ok, message):
    if not ok:
        raise ValueError(message)


def make_certificate():
    # Labels certify c_j >= labels[j-1]/1000.
    labels = [500, 422, 369, 331, 301, 276, 256, 240, 225, 213, 202]
    endpoints = [Q(1, 8), Q(3, 2), Q(2), Q(5, 2), Q(3), Q(4), Q(5),
                 Q(7), Q(10), Q(15), Q(24), None]
    ts = [Q(1, 5), Q(1, 4), Q(1, 4), Q(1, 3), Q(1, 3), Q(1, 3),
          Q(2, 5), Q(1, 2), Q(3, 5), Q(3, 4), Q(1)]
    rows = [(endpoints[i], endpoints[i+1], t) for i, t in enumerate(ts)]
    return [Q(v, 1000) for v in labels], rows


def verify_certificate(bs, rows):
    n = 12
    order = (11**2 - 1) * (11**2 - 11) // 10
    need(order == 1320, "group order")
    need((order - 1) * Q(1, 8)**4 <= 1, "small-S interval")
    need(len(bs) == n-1, "frame list length")
    product = Q(1)
    for j, v in enumerate(bs, 1):
        need(0 < v < 1, "invalid frame constant")
        need((j+1)*(1-v)**j >= 1, "c_j bound at " + str(j))
        product *= (4*v)**j
    need(product >= 1, "weighted geometric mean")
    need(Q(8, 3) + Q(5, 96) < Q(25, 9), "e bound")

    prev = Q(1, 8)
    need(len(rows) > 0, "empty cover")
    for i, (L, R, t) in enumerate(rows):
        need(prev == L and L > 0, "gap or invalid interval")
        need(0 < t <= 1, "invalid t")
        if R is None:
            need(i == len(rows)-1 and t == 1, "invalid infinite interval")
            ends = (L,)
        else:
            need(R > L, "reversed interval")
            ends = (L, R)
        Z = Q(9, 25) * max(Q(1), 5*L/(L+5))
        need(Z >= t*t, "negative-log replacement at " + str(L))
        a, b = t.numerator, t.denominator
        for v in ends:
            lhs = ((v*v/6)*(Z/(t*t))**5)**a
            rhs = (1+v)**(2*b)
            need(lhs >= rhs, "failed endpoint " + str((L, R, t, v)))
        prev = R
    need(prev is None, "missing tail")


def upper_c(r):
    # A strict rational upper bound for 1-(r+1)^(-1/r).
    N = 10000
    lo, hi = 0, N
    while hi-lo > 1:
        mid = (hi+lo)//2
        if (r+1)*(N-mid)**r >= N**r:
            lo = mid
        else:
            hi = mid
    return Q(hi, N)


def check_other_constants():
    params = [(8,4,4), (8,3,2), (9,4,3), (10,4,4),
              (11,4,3), (12,5,4), (13,4,5)]
    for n, b, f in params:
        k = n*(n-1)//2
        prod = Q(1)
        for r in range(1, n):
            prod *= upper_c(r)**r
        # Square (9) and raise to n*k; use 16/e < 6.
        ub = (6**(n*k) * prod**(2*n) *
              Q(n-f, f)**(2*(n-2*b)*k))
        need(ub < 1, "obstruction comparison at " + str((n,b,f)))


def cycle_type(p):
    seen = set()
    lens = []
    for i in range(len(p)):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                k += 1
                j = p[j]
            if k > 1:
                lens.append(k)
    return tuple(sorted(lens))


def asl32_histogram():
    # Linear maps in GL(3,2) are specified by an ordered basis (u,v,w).
    h = Counter()
    for u in range(1, 8):
        for v in range(1, 8):
            if v == u:
                continue
            for w in range(1, 8):
                if w in (u, v, u ^ v):
                    continue
                lin = [((u if i & 1 else 0) ^ (v if i & 2 else 0) ^
                        (w if i & 4 else 0)) for i in range(8)]
                for a in range(8):
                    h[cycle_type([a ^ z for z in lin])] += 1
    return dict(sorted(h.items()))


if __name__ == "__main__":
    bs, rows = make_certificate()
    verify_certificate(bs, rows)
    print("Verified: absolute dominance for PGL(2,11) on 12 points.")
    check_other_constants()
    print("Checked the seven frame-constant obstructions.")
    hist = asl32_histogram()
    need(hist == {():1, (2,2):42, (2,2,2,2):49, (2,4):168,
                  (3,3):224, (4,4):252, (2,6):224, (7,):384},
         "ASL(3,2) histogram mismatch")
    print("ASL(3,2):", hist)
