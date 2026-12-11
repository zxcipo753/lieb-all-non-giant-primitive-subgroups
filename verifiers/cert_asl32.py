#!/usr/bin/env python3
"""Exact certificate for 8 per_AGL(3,2)(A) <= 7 per(A) + prod diag(A).

The two tables give generators of 63 nonnegative polynomials. The verifier
expands them, computes their positive rational multipliers, and checks every
orbit coefficient. No search, input files, or numerical tolerances are needed.
"""

import ast
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, gcd, prod
from pathlib import Path


POINTS = tuple(range(8))
IDENTITY = POINTS
ALL = tuple(permutations(POINTS))


def need(condition, message):
    if not condition:
        raise ArithmeticError(message)


def compose(g, h):
    return tuple(g[i] for i in h)


def inverse(g):
    result = [0] * len(g)
    for i, j in enumerate(g):
        result[j] = i
    return tuple(result)


def parity(values):
    return (-1) ** sum(a > b for i, a in enumerate(values) for b in values[i + 1:])


def affine_group():
    # Choose the images of an origin and of three independent differences.
    group = set()
    for b, c, d in permutations(range(1, 8), 3):
        if d == (b ^ c):
            continue
        linear = (0, b, c, b ^ c, d, b ^ d, c ^ d, b ^ c ^ d)
        for t in POINTS:
            group.add(tuple(x ^ t for x in linear))
    need(len(group) == 1344 and all(parity(g) == 1 for g in group), "affine group")
    return group


def real_orbits(group):
    conjugators = [(g, inverse(g)) for g in sorted(group)]
    orbit_id = {}
    orbits = []
    for p in ALL:
        if p in orbit_id:
            continue
        orbit = {compose(g, compose(p, h)) for g, h in conjugators}
        orbit.update(inverse(q) for q in tuple(orbit))
        need(all(q not in orbit_id for q in orbit), "orbit overlap")
        need(all((q in group) == (p in group) for q in orbit), "affine membership")
        for q in orbit:
            orbit_id[q] = len(orbits)
        orbits.append(tuple(sorted(orbit)))
    need(len(orbits) == 64 and len(orbit_id) == 40320, "real orbit partition")
    need(orbits[0] == (IDENTITY,), "identity orbit")
    return orbit_id, orbits


def solve_exact(matrix, rhs):
    """Solve a square rational system with pivoting and check the residual."""
    n = len(rhs)
    need(len(matrix) == n and all(len(row) == n for row in matrix), "system size")
    a = [[Fraction(v) for v in row] + [Fraction(value)]
         for row, value in zip(matrix, rhs)]
    for k in range(n):
        pivot = next((j for j in range(k, n) if a[j][k]), None)
        need(pivot is not None, "singular coefficient system")
        a[k], a[pivot] = a[pivot], a[k]
        for j in range(k + 1, n):
            if a[j][k]:
                ratio = a[j][k] / a[k][k]
                a[j][k] = Fraction(0)
                for h in range(k + 1, n + 1):
                    a[j][h] -= ratio * a[k][h]
    x = [Fraction(0)] * n
    for k in reversed(range(n)):
        x[k] = (a[k][n] - sum(a[k][j] * x[j] for j in range(k + 1, n))) / a[k][k]
    need(all(sum(aij * xj for aij, xj in zip(row, x)) == value
             for row, value in zip(matrix, rhs)), "nonzero exact residual")
    return x


def primitive_row(values):
    denominator = 1
    for v in values:
        denominator = denominator * v.denominator // gcd(denominator, v.denominator)
    integers = [v.numerator * (denominator // v.denominator) for v in values]
    divisor = 0
    for v in integers:
        divisor = gcd(divisor, v)
    need(divisor > 0 and integers[0] == 0, "row must be nonzero and vanish at I")
    return [v // divisor for v in integers]


def read_block(word):
    block = tuple(map(int, word))
    need(block and block == tuple(sorted(set(block))) and set(block) <= set(POINTS),
         "ordered block")
    return block


@lru_cache(maxsize=None)
def minor_coefficients(d, rank):
    """Coefficient per permutation, apart from its sign, indexed by motion."""
    need(1 <= rank <= d, "spectral index")
    degrees = (0,) + tuple(range(2, d + 1))
    knots = [[Fraction(comb(r, j), comb(d, j)) * Fraction(d, r) ** j if j <= r else 0
              for j in degrees] for r in range(1, d + 1)]
    h = solve_exact(knots, [int(r == rank) for r in range(1, d + 1)])
    return tuple(sum(c * Fraction(comb(d-m, j-m), comb(d, j))
                     for c, j in zip(h, degrees) if j >= m) for m in range(d + 1))


def spectral_row(spec, orbit_id, count):
    factors = []
    used = set()
    for word, rank in spec:
        block = read_block(word)
        need(used.isdisjoint(block), "overlapping spectral factors")
        used.update(block)
        coef = minor_coefficients(len(block), rank)
        options = []
        for perm in permutations(block):
            motion = sum(i != j for i, j in zip(block, perm))
            weight = parity(perm) * coef[motion]
            if weight:
                options.append((tuple(zip(block, perm)), weight))
        factors.append(options)
    row = [Fraction(0)] * count
    for choice in product(*factors):
        p = list(POINTS)
        weight = Fraction(1)
        for assignment, c in choice:
            weight *= c
            for i, j in assignment:
                p[i] = j
        row[orbit_id[tuple(p)]] += weight
    return primitive_row(row)


def contraction_states(b, c, k):
    # Lexicographic order of (matched B subset, matched C tuple, free B, free C).
    for x in combinations(b, k):
        for y in permutations(c, k):
            free_b = tuple(i for i in b if i not in x)
            free_c = tuple(j for j in c if j not in y)
            for u, v in product(permutations(free_b), permutations(free_c)):
                yield tuple(zip(x, y)), u, v


def contraction_triangle(b, c, k, orbit_id):
    need(set(b).isdisjoint(c) and 1 <= k <= min(len(b), len(c)), "matching blocks")
    states = list(contraction_states(b, c, k))
    triangle = []
    for i, (pairs, u, v) in enumerate(states):
        base = list(POINTS)
        for a, e in pairs:
            base[a] = e
        row = bytearray()
        for other_pairs, other_u, other_v in states[:i + 1]:
            p = base[:]
            for a, e in other_pairs:
                p[e] = a
            for a, e in zip(u, other_u):
                p[a] = e
            for a, e in zip(other_v, v):
                p[a] = e
            row.append(orbit_id[tuple(p)])
        triangle.append(row)
    return triangle


def contraction_row(triangle, word, count):
    alphabet = {"=": -2, "-": -1, ".": 0, "+": 1, "#": 2}
    if word == "*":
        weights = [1] * len(triangle)
    else:
        need(all(c in alphabet for c in word), "coefficient alphabet")
        weights = [alphabet[c] for c in word]
    need(len(weights) == len(triangle), "coefficient word length")
    row = [0] * count
    for i, (w, orbits) in enumerate(zip(weights, triangle)):
        if w:
            row[orbits[i]] += w * w
            for j, orbit in enumerate(orbits[:i]):
                row[orbit] += 2 * w * weights[j]
    return primitive_row(row)


def certificate(orbit_id, orbits, group):
    n = len(orbits)
    rows = [spectral_row(spec, orbit_id, n) for spec in SPECTRAL_ROWS]
    triangles = {}
    for b, c, k, word in CONTRACTION_ROWS:
        key = (read_block(b), read_block(c), k)
        if key not in triangles:
            triangles[key] = contraction_triangle(*key, orbit_id)
        rows.append(contraction_row(triangles[key], word, n))
    need((len(SPECTRAL_ROWS), len(CONTRACTION_ROWS), len(rows)) == (6, 57, n - 1),
         "certificate dimensions")
    target = [0] + [len(o) * (7 - 8 * int(o[0] in group)) for o in orbits[1:]]
    coefficients = list(zip(*rows))
    w = solve_exact(coefficients[1:], target[1:])
    need(all(Fraction(1, 200) < value < 129 for value in w), "multiplier enclosure")
    need(all(sum(c * value for c, value in zip(row, w)) == b
             for row, b in zip(coefficients, target)), "64-orbit identity")
    return rows, w


def plane_splits():
    return [tuple(i for i in POINTS if bin(i & s).count("1") % 2 == 0)
            for s in range(1, 8)]


def pairings():
    return [tuple((i, i ^ v) for i in POINTS if i < i ^ v) for v in range(1, 8)]


def cycle_shape(p):
    seen = set()
    lengths = []
    for i in POINTS:
        if i not in seen:
            n = 0
            while i not in seen:
                seen.add(i)
                i = p[i]
                n += 1
            lengths.append(n)
    return tuple(sorted(lengths))


def check_induced_character(group):
    full = Counter(cycle_shape(p) for p in ALL)
    affine = Counter(cycle_shape(p) for p in group)
    inner_products = [[0] * 4 for _ in range(4)]
    for shape, size in full.items():
        fixed_subsets = [1] + [0] * 8
        for length in shape:
            for k in range(8, length - 1, -1):
                fixed_subsets[k] += fixed_subsets[k - length]
        two_row = fixed_subsets[4] - fixed_subsets[3]
        sign = (-1) ** (8 - len(shape))
        values = (1, two_row, sign * two_row, sign)
        induced = Fraction(len(ALL) * affine[shape], size * len(group))
        need(induced == sum(values), "induced character on a conjugacy class")
        for i, x in enumerate(values):
            for j, y in enumerate(values):
                inner_products[i][j] += size*x*y
    need(all(value == (len(ALL) if i == j else 0)
             for i, row in enumerate(inner_products) for j, value in enumerate(row)),
         "irreducible character inner products")


def check_compressions(group):
    # Work in the right-coset-sum basis r Pi_G of the group algebra.
    coset = {}
    reps = []
    for p in ALL:
        if p not in coset:
            for g in group:
                coset[compose(p, g)] = len(reps)
            reps.append(p)
    need(len(reps) == 30 and len(coset) == 40320, "coset index")
    double_sizes = {len({coset[compose(g, p)] for g in group}) for p in reps}
    need(double_sizes == {1, 7, 8, 14} and sum(double_sizes) == len(reps),
         "double coset subdegrees")
    transpositions = []
    for i, j in combinations(POINTS, 2):
        t = list(POINTS)
        t[i], t[j] = t[j], t[i]
        transpositions.append(t)
    adjacency = [[coset[compose(t, p)] for t in transpositions] for p in reps]

    def transposition_sum(vector):
        out = [0] * len(reps)
        for w, neighbors in zip(vector, adjacency):
            for j in neighbors:
                out[j] += w
        return out

    roots = (28, 8, -8, -28)
    unit = [int(i == 0) for i in range(len(reps))]
    components = []
    for root in roots:
        v = unit[:]
        for r in roots:
            if r != root:
                v = [Fraction(a - r*b, root - r) for a, b in zip(transposition_sum(v), v)]
        need(any(v) and transposition_sum(v) == [root * a for a in v], "eigencomponent")
        components.append(v)
    need([sum(col) for col in zip(*components)] == unit, "spectral decomposition")
    # In the degree-30 permutation module every coset diagonal of a central
    # spectral projector is the same. Its trace is 30 times its identity diagonal.
    need([30*v[0] for v in components] == [1, 14, 14, 1], "four dimensions")
    families = [
        (plane_splits(), 1152, (1, Fraction(2, 7), 0, 0), (0, 0, Fraction(2, 7), 1)),
        (pairings(), 384, (1, Fraction(9, 14), Fraction(5, 14), 0),
         (0, Fraction(5, 14), Fraction(9, 14), 1)),
    ]
    signs = {p: parity(p) for p in ALL}
    for family, order, unsigned, signed in families:
        triv = [0] * len(reps)
        alt = [0] * len(reps)
        for item in family:
            if order == 1152:
                left = frozenset(item)
                right = frozenset(POINTS) - left
                stabilizer = [p for p in ALL if frozenset(p[i] for i in left) in (left, right)]
            else:
                # Commuting with the partner involution stabilizes its pairs.
                v = item[0][0] ^ item[0][1]
                stabilizer = [p for p in ALL if all(p[i] ^ p[j] == v for i, j in item)]
            need(len(stabilizer) == order, "wreath subgroup order")
            for p in stabilizer:
                j = coset[p]
                triv[j] += 1
                alt[j] += signs[p]
        for vector, expected in [(triv, unsigned), (alt, signed)]:
            measured = [Fraction(v, len(family) * order) for v in vector]
            predicted = [sum(c * v for c, v in zip(expected, col)) for col in zip(*components)]
            need(measured == predicted, "compressed subgroup spectrum")


# Gaussian integers as integer pairs (real part, imaginary part).
ZERO = (0, 0)
ONE = (1, 0)


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def mul(z, w):
    return z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0]


def conjugate(z):
    return z[0], -z[1]


def modulus_squared(z):
    return z[0]**2 + z[1]**2


def gram(vectors):
    def inner(u, v):
        z = ZERO
        for a, b in zip(u, v):
            z = add(z, mul(conjugate(a), b))
        return z
    need(len(vectors) == 8 and len({len(v) for v in vectors}) == 1, "Gram dimensions")
    return [[inner(u, v) for v in vectors] for u in vectors]


def minor(a, rows, columns, alternating=False):
    # Subset dynamic programming, independent of the group and orbit enumerations.
    d = len(rows)
    dp = [ZERO] * (1 << d)
    dp[0] = ONE
    for mask in range((1 << d) - 1):
        i = rows[bin(mask).count("1")]
        for j, col in enumerate(columns):
            if not mask & (1 << j):
                value = mul(dp[mask], a[i][col])
                if alternating and bin(mask >> (j + 1)).count("1") % 2:
                    value = -value[0], -value[1]
                dest = mask | (1 << j)
                dp[dest] = add(dp[dest], value)
    return dp[-1]


def boxed_rhs(a, permanent):
    split_terms = 0
    for h in plane_splits():
        c = tuple(i for i in POINTS if i not in h)
        for alternating in (False, True):
            left = minor(a, h, h, alternating)
            right = minor(a, c, c, alternating)
            cross = minor(a, h, c, alternating)
            need(left[1] == right[1] == 0, "real principal minor")
            split_terms += left[0]*right[0] + modulus_squared(cross)
    det = minor(a, POINTS, POINTS, True)
    need(det[1] == 0, "real determinant")
    return Fraction(7*split_terms - permanent - det[0], 12)


def check_sample(tag, vectors, group, orbits, rows, weights):
    a = gram(vectors)
    diagonal = prod(a[i][i][0] for i in POINTS)
    full = minor(a, POINTS, POINTS)
    pg = ZERO
    for p in group:
        z = ONE
        for i, j in enumerate(p):
            z = mul(z, a[i][j])
            if z == ZERO:
                break
        pg = add(pg, z)
    need(full[1] == pg[1] == 0 and 0 <= pg[0] <= full[0], "real group sums: " + tag)
    gap = 7*full[0] + diagonal - 8*pg[0]
    need(full[0] >= diagonal and gap >= 0, "dominance: " + tag)
    if tag == "zero diagonal":
        need(diagonal == full[0] == pg[0] == 0, tag)
        return
    need(diagonal > 0, "normalization")
    rhs = boxed_rhs(a, full[0])
    need(rhs >= pg[0], "compressed upper bound: " + tag)
    if tag in ("identity", "repeated pair"):
        expected = 1 if tag == "identity" else 2
        need(full[0] == expected*diagonal and pg[0] == diagonal and rhs == 8*diagonal,
             "counterexample to scalar identity")
    if tag == "complex middle":
        need(Fraction(full[0], diagonal) == Fraction(466, 63)
             and Fraction(pg[0], diagonal) == Fraction(13453, 11025), "interior sample")
        need(any(mul(mul(a[i][j], a[j][k]), a[k][i])[1]
                 for i, j, k in combinations(POINTS, 3)), "genuinely complex triangle")
        # Evaluate all 63 inequalities at this complex Gram matrix independently.
        means = []
        for orbit in orbits:
            zsum = ZERO
            for p in orbit:
                z = ONE
                for i, j in enumerate(p):
                    z = mul(z, a[i][j])
                zsum = add(zsum, z)
            need(zsum[1] == 0, "real orbit sum")
            means.append(Fraction(zsum[0], len(orbit)))  # unnormalized, common factor diagonal
        values = [sum(c*y for c, y in zip(row, means)) for row in rows]
        need(all(v >= 0 for v in values) and sum(x*v for x, v in zip(weights, values)) == gap,
             "independent Gaussian-integer evaluation of certificate")
    if tag == "rank one":
        need(full[0] == 40320*diagonal and pg[0] == 1344*diagonal, tag)


def sanity(group, orbits, rows, weights):
    basis = [[ONE if i == j else ZERO for j in POINTS] for i in POINTS]
    repeat = basis[:]
    repeat[1] = basis[0]
    phases = [ONE, (0, 1), (-1, 0), (0, -1)]
    shared = [ZERO, ONE, (0, 1), (-1, 0), (1, 1), (1, -1), (0, -1), (2, 1)]
    mixed = [[ONE, shared[i]] + [(2, 0) if i == j else ZERO for j in POINTS] for i in POINTS]
    zero = basis[:]
    zero[0] = [ZERO] * 8
    for tag, sample in [("identity", basis), ("repeated pair", repeat), ("complex middle", mixed),
                        ("rank one", [[phases[i % 4]] for i in POINTS]), ("zero diagonal", zero)]:
        check_sample(tag, sample, group, orbits, rows, weights)


# Each pair in a spectral row gives a block and a flat-spectrum interpolation index.
# A contraction row gives B, C, k and its integer coefficient word in state order.
# '=' is -2, '-' is -1, '.' is 0, '+' is 1 and '#' is 2. '*' means all ones.
SPECTRAL_ROWS = (
    (('01', 2), ('234567', 5)),
    (('012', 2), ('34567', 1)),
    (('0123', 3), ('4567', 4)),
    (('01234567', 1),),
    (('01234567', 7),),
    (('1234567', 6),),
)

CONTRACTION_ROWS = (
    ("0", "123456", 1,
     "......#-#---=+=++++-+.-.......=+=+++#-#----+-.+.#-#---=+=+++.......+.-+-=+=+++#-"
     "#---.......-.+-++-+.-.-+-.+..+.-+-.-.+-+......-#--#-+-+.-.=+=+++......+=++=+-+-."
     "+.#-#----#--#-+=++=+.+.-+-......+-+.-.-+-.+..+.-+-.-.+-+=+=+++#-#---.......-.+-+"
     "......+-+.-.-#--#-+=++=+......-+-.+.+=++=+-#--#-+-+.-.-+-.+..+.-+-.-.+-+-#--#-+="
     "++=+.+.-+-......+=++=+-#--#-.-.+-+......---#-#+.+-.-......+=++=+---#-#.+.-+-+=++"
     "=+......+.+-.-.+.-+--+-.+.-.-+.+......+=++=+-+-.+.#-#---+=++=+......-.-+.+#-#---"
     "+.+-.----#-#......+++=+=+.+-.-.+.-+--+-.+.-.-+.+---#-#.+.-+-+=++=+............-+"
     "-.+.+=++=+-#--#-+++=+=-.-+.+......-#--#-+.+-.-.+.-+--+-.+.-.-+.++.+-.----#-#...."
     "..+++=+=.+.-+----#-#+++=+=......-+-.+.......+++=+=---#-#-.-+.++++=+=......---#-#"),
    ("01", "23456", 2,
     "+--++--++--+-++--+=##==#-++--+-++--+-++--+#==##=-++--+-++--+-++--+#==##=-++--+-+"
     "+--++--++-=##==##==##==##==#=##==##==##="),
    ("01", "23456", 2,
     "+--++-=##==##==##=-++--+-++--+#==##==##==#+--++-#==##==##==#+--++--++--+=##==##="
     "=##=-++--++--++-+--++--++--++--++--++--+"),
    ("01", "234567", 2,
     "....+-..-+....+-..-+......-+-+..+-+-+--+..+--+....+-+-..-+-+-++-..-++-..-+-+..+-"
     "..+-+-..+-..-+-++-+-..-+..-+-+..-+..+-+-....=#..#=....=#..#=......+-#=..=#-+-+#="
     "..=#+-....=#-+..+-#=#=-+..+-=#..+-#=..-+..=#=#..-+..#=+-=#-+..#=..+-+-..#=..-+=#"
     "..+-#=..=#-+-+#=..=#+-....-+-+..+-+-+--+..+--+....+-+-..-+-+-++-..-++-....-+-+.."
     "+-+-+--+..+--+..+-....-+........-+....+-..=#-+..+-#=#=-+..+-=#....+-+-..-+-+-++-"
     "..-++-....-+-+..+-+-+--+..+--+..-+....+-........+-....-+..+-+-..-+-+-++-..-++-.."
     "+-#=..-+..=#=#..-+..#=+--+-+..+-..+-+-..+-..-+-+..+-+-..-+-+-++-..-++-..+-....-+"
     "........-+....+-..-+-+..+-+-+--+..+--+..=#-+..#=..+-+-..#=..-+=#+-+-..-+..-+-+.."
     "-+..+-+--+....+-........+-....-+..-+-+..+-+-+--+..+--+....+-+-..-+-+-++-..-++-.."),
    ("01", "234567", 2,
     "........................##----##--------##----####----##--------##----##++++==++"
     "==++++==++==++++++++==++==++++==++==++++........................##----##--------"
     "##----####----##--------##----##++++==++==++++==++==++++++++==++==++++==++==++++"
     "##----##--------##----####----##--------##----####----##--------##----##........"
     "........................................##----##--------##----####----##--------"
     "##----####----##--------##----##................................................"
     "++++==++==++++==++==++++++++==++==++++==++==++++................................"
     "................==++++==++++++++==++++==++++==++==++++==++==++++++++==++==++++=="
     "++==++++................................................==++++==++++++++==++++=="),
    ("01", "234567", 2,
     "........................#==##==##==##==##==##==#=##==##==##==##==##==##==##==##="
     "=##==##==##==##=#==##==##==##==##==##==#........................=##==##==##==##="
     "=##==##=#==##==##==##==##==##==##==##==##==##==##==##==#=##==##==##==##==##==##="
     "=##==##==##==##==##==##=#==##==##==##==##==##==#-++--++--++--++--++--++-........"
     "........................................#==##==##==##==##==##==#=##==##==##==##="
     "=##==##=+--++--++--++--++--++--+................................................"
     "#==##==##==##==##==##==#=##==##==##==##==##==##=................................"
     "................+--++--++--++--++--++--+=##==##==##==##==##==##=#==##==##==##==#"
     "#==##==#................................................-++--++--++--++--++--++-"),
    ("01", "234567", 2,
     "........................+--++--++--++--++--++--+-++--++--++--++--++--++-+--++--+"
     "+--++--++--++--+-++--++--++--++--++--++-........................+--++--++--++--+"
     "+--++--+-++--++--++--++--++--++-+--++--++--++--++--++--+-++--++--++--++--++--++-"
     "-++--++--++--++--++--++--++--++--++--++--++--++-................................"
     "........................................+--++--++--++--++--++--++--++--++--++--+"
     "+--++--+........................................................................"
     "-++--++--++--++--++--++--++--++--++--++--++--++-................................"
     "........................................+--++--++--++--++--++--++--++--++--++--+"
     "+--++--+........................................................................"),
    ("01", "234567", 2,
     "..........................#=#=..#=#==#=#..=#=#....#=#=..#=#==#=#..=#=#..#=#=..=#"
     "..#==#..#=..=#=##=#=..=#..#==#..#=..=#=#..........................#=#=..#=#==#=#"
     "..=#=#....#=#=..#=#==#=#..=#=#..#=#=..=#..#==#..#=..=#=##=#=..=#..#==#..#=..=#=#"
     "..#=#=..#=#==#=#..=#=#....#=#=..#=#==#=#..=#=#....#=+-..+-#==#-+..-+=#.........."
     "..........................................#=#=..#=#==#=#..=#=#....#=#=..#=#==#=#"
     "..=#=#....+-#=..#=+--+=#..=#-+.................................................."
     "#=#=..=#..#==#..#=..=#=##=#=..=#..#==#..#=..=#=#................................"
     "..................=#-+..-+=##=+-..+-#=..#=#=..=#..#==#..#=..=#=##=#=..=#..#==#.."
     "#=..=#=#..................................................-+=#..=#-++-#=..#=+-.."),
    ("01", "234567", 2,
     "..........................++--..--++--++..++--....--++..++--++--..--++..++--..--"
     "..++++..--..--++--++..++..----..++..++--..........................--++..++--++--"
     "..--++....++--..--++--++..++--..--++..++..----..++..++--++--..--..++++..--..--++"
     "..--++..++--++--..--++....++--..--++--++..++--............................--++.."
     "++--++--..--++....++--..--++--++..++--....++--..--++--++..++--....--++..++--++--"
     "..--++............................++--..--++--++..++--....--++..++--++--..--++.."
     "--++..++..----..++..++--++--..--..++++..--..--++..++--..--++--++..++--....--++.."
     "++--++--..--++..........................++--..--..++++..--..--++--++..++..----.."
     "++..++--..--++..++--++--..--++....++--..--++--++..++--.........................."),
    ("01", "234567", 2,
     "..........................+--+..+--+-+-+..+-+-....-++-..-++-+-+-..-+-+..+--+..-+"
     "..+-+-..-+..-++--++-..+-..-+-+..+-..+--+..........................+--+..+--+-+-+"
     "..+-+-....-++-..-++-+-+-..-+-+..+--+..-+..+-+-..-+..-++--++-..+-..-+-+..+-..+--+"
     "..-++-..-++-+-+-..-+-+....-++-..-++-+-+-..-+-+....#=......=#=#......#=.........."
     "..........................................+--+..+--+-+-+..+-+-....+--+..+--+-+-+"
     "..+-+-......#=..=#....#=..=#...................................................."
     "-++-..+-..-+-+..+-..+--+-++-..+-..-+-+..+-..+--+................................"
     "..................=#......#=#=......=#..+--+..-+..+-+-..-+..-++-+--+..-+..+-+-.."
     "-+..-++-....................................................=#..#=....=#..#=...."),
    ("01", "234567", 2,
     "..........................+-......-+-+......+-......+-..-+....+-..-+....-+....+-"
     "........+-....-+..-+......+-+-......-+..............................+-..-+....+-"
     "..-+......+-......-+-+......+-....-+......+-+-......-+..-+....+-........+-....-+"
     "....+-..-+....+-..-+......+-......-+-+......+-.................................."
     "..........................................+-......-+-+......+-......+-..-+....+-"
     "..-+............................................................................"
     "..-+......+-+-......-+..-+....+-........+-....-+................................"
     "........................................-+....+-........+-....-+..-+......+-+-.."
     "....-+.........................................................................."),
    ("01", "234567", 2,
     "............................+-..+-....-+..-+......+-......+--+......-+....+-...."
     "..+--+......-+..+-....-+........+-....-+..........................+-......+--+.."
     "....-+......+-..+-....-+..-+....+-....-+........+-....-+..+-......+--+......-+.."
     "..+-......+--+......-+......+-..+-....-+..-+......#=+-..+-#==#-+..-+=#.........."
     "............................................+-..+-....-+..-+......+-......+--+.."
     "....-+....+-#=..#=+--+=#..=#-+.................................................."
     "+-....-+........+-....-+..+-......+--+......-+.................................."
     "..................=#-+..-+=##=+-..+-#=....+-......+--+......-+..+-....-+........"
     "+-....-+..................................................-+=#..=#-++-#=..#=+-.."),
    ("012", "3456", 3, "*"),
    ("012", "34567", 2,
     "##############################++++++++++++++++++######++++++++++++++++++######++"
     "++++++++++++++++######++++++++++++++++++##############################++++++++++"
     "++++++++######++++++++++++++++++######++++++++++++++++++######++++++++++++++++++"
     "##############################++++++++++++++++++######++++++++++++++++++######++"
     "++++++++++++++++######++++++++++++++++++"),
    ("012", "34567", 2, "*"),
    ("012", "34567", 2,
     "++++++++++++++++++++++++++++++..................++++++..................++++++.."
     "................++++++..................++++++++++++++++++++++++++++++.........."
     "........++++++..................++++++..................++++++.................."
     "++++++++++++++++++++++++++++++..................++++++..................++++++.."
     "................++++++.................."),
    ("012", "34567", 3,
     "++++++++++++++++++++++++++++++++....++....++....++++++++....++....++....++++++++"
     "....++....++....++++++++....++....++...."),
    ("012", "34567", 3,
     "+-+-#=+-=#-+-+=#+-#=+-+-+-..-+=#..+-+--+..-+..#=+-+-..=#-+..+-..=#-++-....+-+--+"
     "..-++-#=..=#..+--+..+--+=#..+-..+-=#-+.."),
    ("012", "34567", 3,
     "+-+-..-+..+--+..+-..-+-+=#-+-++-..+-#=....-+..-+#=-+-+-++-..-+..-+#=....+-+-=#=#"
     "....+--+..+-..+-+-+-#=+--+..=#....-++-.."),
    ("012", "34567", 3,
     "+--++--++--++--++--++--+-++--++-=#=#-+=#-++--+=#+--++--+=#=#+--+=#-+=#-+-++--++-"
     "-+=#-+=#-++-=#=#+--++--+=#-++--+=#-+=#=#"),
    ("012", "34567", 3,
     "+-..#=+-=#....=#+-#=..+-+-..-+=#..+-..-+..-+..#=+-+-..=#-+..+-..=#..+-....+-+-.."
     "..-++-#=..=#..+--+..+--+=#......+-=#-+.."),
    ("012", "34567", 3,
     "+-..+-+--+....-++-+-..+-+-+--+-+-+#=..=##=-+=##=+-+--+-+=#+-+-#==#..#==#-++-+-.."
     "#==#+-#==#-+-+#=-++-+--+=##=..=##=-+=#+-"),
    ("012", "34567", 3,
     "+-....-+........-+....+--+....+--+....-+=#..#=+-+-....-++--+..+-+--+=#-+....+--+"
     "+-#=-+-+-+-++--+....-+..-+=#..#=+-+-..+-"),
    ("012", "34567", 3,
     "+-....-+........-+....+--+........#=+-..=#..+-..+-......#=..+-+-+-..-+......+-.."
     "+-....-+......=#....-++-..=#+-+-+-..-+.."),
    ("012", "34567", 3,
     "+-......+-+-+-+-......+-........+--+..+-..+--+-++-+-+-+-....+-=#..+-..#=+-+-+-+-"
     "=#..+-..#=+-............+-....-+-+..+--+"),
    ("012", "34567", 3,
     "..+-#=..=#-+-+=#..#=+-....-+..=#+--++-+-=#..#=......+-=#+--+..=#..-+-+#=+-....-+"
     "=#+-....#==#+--+..-+......=#+-#=-+=#+--+"),
    ("012", "34567", 3,
     "..+-......+--+......-+..-+..+-....=#-+#=........+-+-....=#........-+#=....-+-++-"
     "..#=..........=#-+..+-......+-..#=..=#.."),
    ("012", "34567", 3,
     "....+-..+-....-+..-+......+-..+--+-+..-+#=..#=-+....+--+-+-+..#=-+..-+#=-+......"
     "#=-+..-+#=+--+-+..-+....-+#=..#=-+-+-+-+"),
    ("012", "34567", 3,
     "................................+-#=..#=+-..+-#=........#=+-..+-#=..#=+-........"
     "+-#=..#=+-..+-#=........#=+-..+-#=..#=+-"),
    ("012", "34567", 3,
     "................................+-+-..+-#=..#=+-........+-+-..#=+-..+-#=........"
     "#=+-..+-#=..+-+-........+-#=..#=+-..+-+-"),
    ("0123", "4567", 1, "*"),
    ("0123", "4567", 2,
     "....+--+............+--+-++-............-++-....-++-....-++-+--+-++-........+--+"
     "-++-+--+....+--+....+--+............+--+-++-............-++-........+--+........"
     "....+--+-++-............-++-....-++-....-++-+--+-++-........+--+-++-+--+....+--+"
     "....+--+............+--+-++-............-++-...."),
    ("0123", "4567", 3, "*"),
    ("0123", "4567", 3,
     "+#+=#-#+#-+=#-+=-=+=#-=-#+#-+=+#+=#-+=#-=-#-+=-=#++-#=+##=+-+-#==-#=+--=+##=+-#+"
     "+-#=#=+--=+-#==-"),
    ("0123", "4567", 3,
     "+#...#+.#-.=#.+=.-=...=-#+..+=.+=.#..=.#-.#-..-=..#+=+.=.#-..+=.#.-#-=..-.=#..=#"
     ".+.+-.-.=#..=#.+"),
    ("0123", "4567", 4, ".++.---....+-.+-.+.#.--."),
    ("0124", "3567", 2,
     "#==#-++-+--+=##=+--+-++-+--+-++-+--+-++-+--++--+-++-#==#-++-+--+-++-+--+=##=+--+"
     "-++-+--++--++--++--+-++-+--+-++-#==#-++-+--+=##=+--++--++--+-++-+--+-++-#==#-++-"
     "+--+-++-+--++--++--+=##=+--+-++--++-+--+-++-+--+-++-#==#+--++--+-++-+--+=##=+--+"
     "+--+-++-+--++--++--+-++-+--+-++-#==#-++-+--+=##="),
    ("0124", "3567", 2, "*"),
    ("0124", "3567", 2,
     "+--+-++-....-++-+--+............+--+-++-+--++--+-++-+--+............+--+-++-+--+"
     "....+--++--++--+........+--+-++-+--+....+--+-++-....+--++--+-++-+--+....+--+...."
     "+--+....+--++--++--+-++-+--+........+--+....+--+....+--++--++--+-++-+--+-++-...."
     "+--+........+--++--+-++-+--+....+--+-++-....-++-"),
    ("0124", "3567", 2,
     "....+--+#==#....+--+#==##==##==#....+--++--+....+--+#==##==##==##==#....#==#+--+"
     "=##=+--+....-++-#==##==#....+--+....=##=+--+....=##=....-++--++-+--+#==#....#==#"
     "....=##=+--+....-++-....-++-=##=#==#....=##=+--+=##==##=....-++--++--++-=##==##="
     "....=##==##=....-++--++--++-=##=....-++-=##=...."),
    ("0124", "3567", 2,
     "....+--+#==#........+--++--+#==#........+--+....+--++--++--++--++--+....+--++--+"
     "-++-+--+....-++-#==#+--+............-++-+--+....=##=....-++-........+--+....#==#"
     "....-++-+--+............-++-=##=+--+....-++-+--+-++--++-....-++--++--++--++--++-"
     "....-++-=##=........-++--++-=##=........-++-...."),
    ("0124", "3567", 2,
     "....+--++--+....+--++--++--++--+....+--++--+....+--+#==#+--++--++--+....#==#+--+"
     "-++-+--+....-++-+--++--+....+--+....-++-+--+....-++-....-++--++-+--++--+....+--+"
     "....-++-+--+....-++-....-++--++-+--+....-++-+--+-++-=##=....-++--++--++-=##=-++-"
     "....-++--++-....-++--++--++--++-....-++--++-...."),
    ("0124", "3567", 2,
     "....+--+-++-....+--+-++--++--++-....+--++--+....+--+....#==#-++-................"
     "+--+=##=....-++-+--+........-++-....=##=........+--+....#==#-++--++-#==#....+--+"
     "........=##=....-++-........+--+-++-........+--+=##=........#==#-++-........+--+"
     "....+--+-++-....+--+-++--++--++-....+--++--+...."),
    ("0124", "3567", 3,
     "++.++++++-+.+++.+-.++-.-+++-+.++.++++.++-++-.+-.+-++.++.++-+++.+++-+-..+-+.+++.+"
     "-+++-+-..+++.+++"),
    ("0124", "3567", 3,
     "++.-.#=.#...#+=..+.-.-..++.-=..=.-#+...#+.#..-..--#+.=+.-+...=..#.+#.....-.++..#"
     "-+-=+....#...#.="),
    ("0124", "3567", 3,
     "+.+++..++#.++..++#+++#++.++#.++.+++..++.#++#+++++#.++..++.#++.+++.#+++++#++..++."
     "#++.#++++++.+++."),
    ("0124", "3567", 3,
     "+=+--.#-+.-++.+-..-+-...=+-.+--#-++.-+-...+.+-..-..--=.++#.+.-.+-+.-.+-+.++#.+-."
     ".--=.+.-+-.+.-+-"),
    ("0124", "3567", 3,
     "+=.++==+++=#+==#++.+++.+=+++=#+=.++==#+=++++.++.++=+#==#+=+++=.++=+++..+++#==+#="
     "+++=+++..++=.++="),
    ("0124", "3567", 3,
     ".##.-+=.++..+.-..+-.-=-.#.-=-..=-.+...-++.++#..-.=+..=...#+..---+.++.-#-+..#...+"
     "=..=+-.#-+..-+--"),
    ("0124", "3567", 3,
     ".+-++++.+#+=+++=.#-++#-++.+#+=.+-++++=++#.+#-++-+#+.=++=++#..+-+++#++--+#+=++.=+"
     "#.++#++--+.+-+++"),
    ("0124", "3567", 3,
     ".+..-..-..+-...-....-...-.+..++.....-++.............-..-.+.-...-.+.....-..+-.++."
     ".....+.....-..+."),
    ("0124", "3567", 3,
     ".+...++..=+..++..=...=.-+..=+..+...++..+=..=..-..=+..++..+=..+...+=.-...=..++..+"
     "=..+=.-....+...+"),
    ("0124", "3567", 3,
     "...#.+..=...=.-....#........+....=#....-..#..=..#.+.....#....-..=..=.....=.....-"
     "..=......#...#.+"),
    ("0124", "3567", 3,
     "....+..#...#...#..+.+.....-..==.-....=-.............#..#...#...+.....+.+..=..==."
     ".....-..-.....-."),
    ("0124", "3567", 4, "#+-++++#+-++++++#--++--="),
    ("0124", "3567", 4, "#.-++..#+-.++..+#--++--="),
    ("0124", "3567", 4, "...+-...-.=-+#.+...+-..."),
)


def main():
    source = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    need(not any(isinstance(node, ast.Assert) for node in ast.walk(source)), "optimization safety")
    group = affine_group()
    orbit_id, orbits = real_orbits(group)
    rows, multipliers = certificate(orbit_id, orbits, group)
    check_induced_character(group)
    check_compressions(group)
    sanity(group, orbits, rows, multipliers)
    print("ASL(3,2): 1344 elements, 64 real orbits.")
    print("63 positive rational multipliers; all 64 coefficient residuals are zero.")
    print("All four compressed spectra verified. Proposed scalar identity at P=2: 1 versus 8.")
    print("Five exact Gram checks passed, including a genuinely complex interior example.")
    print("PROVED: 8 per_G(A) <= 7 per(A) + product of diagonal entries, for every Hermitian PSD A.")


if __name__ == "__main__":
    main()
