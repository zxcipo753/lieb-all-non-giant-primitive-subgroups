"""Standalone exact certificate for PGammaL(2,8) (principal and higher degrees). Python 3.10+. See paper/main.tex."""

from collections import Counter, defaultdict, namedtuple
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt, lcm, prod


def need(condition, message):
    if not condition:
        raise ArithmeticError(message)


def inverse(p):
    return bytes(map(p.index, range(len(p))))


def parity(p):
    return (-1) ** sum(x > y for i, x in enumerate(p) for y in p[i + 1 :])


def cycles(p):
    seen = set()
    result = []
    for i in range(len(p)):
        if i in seen:
            continue
        cycle = []
        while i not in seen:
            cycle.append(i)
            seen.add(i)
            i = p[i]
        if len(cycle) > 1:
            result.append(tuple(cycle))
    return result


def translation(p):
    return p.ljust(256, b"\0")


def key(p):
    return int.from_bytes(p, "little")


def gf8mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a & 8:
            a ^= 11
        b >>= 1
    return out


def permutation_group(name):
    if name == "asl":
        group = {}
        for b, c, d in permutations(range(1, 8), 3):
            if d == b ^ c:
                continue
            linear = (0, b, c, b ^ c, d, b ^ d, c ^ d, b ^ c ^ d)
            for t in range(8):
                group[bytes(x ^ t for x in linear)] = 0
        need(len(group) == 1344, "affine order")
        return group
    q = 8 if name == "pg" else 5
    add = (lambda x, y: x ^ y) if q == 8 else (lambda x, y: (x + y) % 5)
    mul = gf8mul if q == 8 else (lambda x, y: (x * y) % 5)
    inv = [0] + [next(y for y in range(q) if mul(x, y) == 1) for x in range(1, q)]
    frob = bytes(mul(x, x) for x in range(q)) + bytes([q])
    group = {}
    for a in (0, 1):
        for b in range(q) if a else (1,):
            for c, d in product(range(q), repeat=2):
                ad, bc = mul(a, d), mul(b, c)
                if ad == bc or (name == "psl" and (ad - bc) % 5 not in (1, 4)):
                    continue
                p = []
                for x in range(q):
                    u, v = add(mul(a, x), b), add(mul(c, x), d)
                    p.append(mul(u, inv[v]) if v else q)
                p = bytes(p + [mul(a, inv[c]) if c else q])
                for j in range(3 if q == 8 else 1):
                    need(p not in group, "projective normalization")
                    group[p] = j if q == 8 else int((ad - bc) % 5 not in (1, 4))
                    p = frob.translate(translation(p))
    need(len(group) == {"pg": 1512, "pgl": 120, "psl": 60}[name], "projective order")
    return group


def check_group_law(name, group):
    identity = bytes(range(len(next(iter(group)))))
    modulus = {"asl": 1, "psl": 1, "pgl": 2, "pg": 3}[name]
    reached = {identity}
    generators = []
    for g in sorted(group):
        if g in reached:
            continue
        generators.append((translation(g), group[g]))
        pending = list(reached)
        while pending:
            h = pending.pop()
            for gt, exponent in generators:
                p = h.translate(gt)
                need(
                    p in group and group[p] == (exponent + group[h]) % modulus,
                    "group closure and quotient homomorphism",
                )
                if p not in reached:
                    reached.add(p)
                    pending.append(p)
    need(reached == set(group), "generated group")
    if name == "pgl":
        need(all(parity(p) == (-1) ** e for p, e in group.items()), "permutation sign")


class Orbits:
    """Real coordinates first, then sqrt(3) times the oriented imaginary averages."""

    def __init__(self, group):
        self.n = len(next(iter(group)))
        self.points = bytes(range(self.n))
        conjugators = [(inverse(g), translation(g)) for g in group]
        self.lookup = {}
        self.reps, self.sizes, self.pairs = [], [], []
        for perm in permutations(self.points):
            p = bytes(perm)
            if key(p) in self.lookup:
                continue
            o = len(self.reps)
            self.reps.append(p)
            pt = translation(p)
            pos = {h.translate(pt).translate(gt) for h, gt in conjugators}
            if inverse(p) in pos:
                neg = set()
                self.pairs.append(-1)
            else:
                qt = translation(inverse(p))
                neg = {h.translate(qt).translate(gt) for h, gt in conjugators}
                need(len(pos) == len(neg) and pos.isdisjoint(neg), "orientation")
                self.pairs.append(sum(i >= 0 for i in self.pairs))
            self.lookup.update((key(g), o) for g in pos)
            self.lookup.update((key(g), ~o) for g in neg)
            self.sizes.append(len(pos) + len(neg))
        self.real = len(self.sizes)
        self.dim = self.real + sum(i >= 0 for i in self.pairs)
        need(len(self.lookup) == sum(self.sizes) == factorial(self.n), "orbit partition")
        need(self.sizes[0] == 1 and self.reps[0] == self.points, "identity coordinate")

    def real_id(self, p):
        o = self.lookup[key(p)]
        return o if o >= 0 else ~o


def primitive(values):
    den = lcm(*(v.denominator for v in values))
    row = [int(v * den) for v in values]
    div = gcd(*row)
    need(div > 0, "empty polynomial")
    return tuple(v // div for v in row)


def matchings(b, c, k):
    return [tuple(zip(x, y)) for x in combinations(b, k) for y in permutations(c, k)]


def split_terms(space, b, c, sectors):
    """Enumerate p once for a split. The two matching indices determine its scalar."""
    b, c = tuple(b), tuple(c)
    support = tuple(sorted(b + c))
    need(len(set(support)) == len(support) and set(support) <= set(space.points), "disjoint blocks")
    need(tuple(sorted(b)) == b and tuple(sorted(c)) == c, "block orders")
    need(all(1 <= k <= min(len(b), len(c)) for k in sectors), "crossing count")
    fixed = sum(i << (8 * i) for i in space.points if i not in support)
    indices = {k: {m: i for i, m in enumerate(matchings(b, c, k))} for k in sectors}
    for tb in combinations(support, len(b)):
        k = sum(i in c for i in tb)
        if k not in indices:
            continue
        tc = tuple(z for z in support if z not in tb)
        index = indices[k]
        left = []
        for pb in permutations(tb):
            i = index[tuple((u, v) for u, v in zip(b, pb) if v in c)]
            s = parity(tuple(v for v in pb if v in b))
            code = fixed + sum(v << (8 * u) for u, v in zip(b, pb))
            left.append((code, i, s))
        for pc in permutations(tc):
            j = index[tuple(sorted((v, u) for u, v in zip(c, pc) if v in b))]
            t = parity(tuple(v for v in pc if v in c))
            code = sum(v << (8 * u) for u, v in zip(c, pc))
            for left_code, i, s in left:
                if i <= j:
                    yield k, i, j, s, t, space.lookup[code + left_code]


def ordered_states(b, c, k):
    out = []
    for matching in matchings(b, c, k):
        lb, rc = zip(*matching)
        u = tuple(x for x in b if x not in lb)
        v = tuple(x for x in c if x not in rc)
        for left, right in product(permutations(u), permutations(v)):
            out.append((matching, left, right))
    return out


def ordered_terms(space, b, c, k):
    states = ordered_states(b, c, k)
    fixed = sum(i << (8 * i) for i in space.points if i not in b + c)
    forward = [sum(y << (8 * x) for x, y in m) for m, _, _ in states]
    backward = [sum(x << (8 * y) for x, y in m) for m, _, _ in states]

    @lru_cache(None)
    def code(u, v):
        return sum(y << (8 * x) for x, y in zip(u, v))

    for i, (_, u, v) in enumerate(states):
        start = fixed + forward[i]
        for j in range(i, len(states)):
            _, s, t = states[j]
            o = space.lookup[start + backward[j] + code(u, s) + code(t, v)]
            yield i, j, 1, 1, o


def partitions(n, bound=None):
    if n == 0:
        yield ()
    else:
        for k in range(min(n, bound if bound is not None else n), 0, -1):
            for rest in partitions(n - k, k):
                yield (k,) + rest


def shape(p):
    parts = tuple(sorted((len(c) for c in cycles(p)), reverse=True))
    return parts + (1,) * (len(p) - sum(parts))


def class_size(s):
    out = factorial(sum(s))
    for k, m in Counter(s).items():
        out //= k**m * factorial(m)
    return out


def disjoint(a, b):
    out = Counter()
    for s, x in a.items():
        for t, y in b.items():
            out[tuple(sorted(s + t, reverse=True))] += x * y
    return out


def elementary_solve(matrix, rhs):
    n = len(rhs)
    a = [[Q(x) for x in row] + [Q(t)] for row, t in zip(matrix, rhs)]
    for i in range(n):
        j = next((j for j in range(i, n) if a[j][i]), None)
        need(j is not None, "spectral interpolation")
        a[i], a[j] = a[j], a[i]
        a[i] = [v / a[i][i] for v in a[i]]
        for j in range(n):
            if j != i and a[j][i]:
                t = a[j][i]
                a[j] = [x - t * y for x, y in zip(a[j], a[i])]
    return [row[-1] for row in a]


@lru_cache(None)
def atom(tag):
    if "*" in tag:
        out = {(): 1}
        for factor in tag.split("*"):
            out = disjoint(out, atom(factor))
        return out
    name = tag[0]
    d, *param = map(int, tag[1:].split("."))
    if name == "I":
        return {(1,) * d: 1}
    if name == "M":
        (k,) = param
        need(1 <= 2 * k <= d, "matching size")
        return {(2,) * k + (1,) * (d - 2 * k): 1}
    if name in ("P", "D"):
        return {
            s: class_size(s) * ((-1) ** (d - len(s)) if name == "D" else 1) for s in partitions(d)
        }
    (k,) = param
    if name in ("L", "F"):
        need(1 <= k < d, "block size")
        base = "P" if name == "L" else "D"
        a = Counter(atom(base + str(d)))
        a.subtract(disjoint(atom(base + str(k)), atom(base + str(d - k))))
        return {s: x if name == "L" else -x for s, x in a.items() if x}
    need(name == "S" and 1 <= k <= d, "spectral tag")
    js = (0,) + tuple(range(2, d + 1))
    knots = [
        [Q(comb(r, j), comb(d, j)) * Q(d, r) ** j if j <= r else 0 for j in js]
        for r in range(1, d + 1)
    ]
    h = elementary_solve(knots, [int(r == k) for r in range(1, d + 1)])
    out = Counter()
    for j, coef in zip(js, h):
        for s, x in disjoint(atom("D" + str(j)), atom("I" + str(d - j))).items():
            out[s] += coef * x
    return out


def central_row(space, tag):
    poly = atom(tag)
    need(all(sum(s) == space.n for s in poly), "central support")
    row = [
        Q(poly.get(shape(p), 0) * size, class_size(shape(p)))
        for p, size in zip(space.reps, space.sizes)
    ]
    need(row[0] == 0, "central row at identity")
    return primitive(row)


def qmul(x, y, trace, norm_constant):
    a, b = x
    c, d = y
    return a * c + norm_constant * b * d, a * d + b * c + trace * b * d


def classes_of(group):
    conjugators = [(inverse(g), translation(g)) for g in group]
    classes, index = [], {}
    for g in sorted(group):
        if g not in index:
            cls = sorted({h.translate(translation(g)).translate(t) for h, t in conjugators})
            need(all(u in group and u not in index for u in cls), "conjugacy partition")
            index.update((u, len(classes)) for u in cls)
            classes.append(cls)
    need(len(index) == len(group), "conjugacy coverage")
    return classes, index


def character_table(name, group):
    classes, index = classes_of(group)
    sizes = [len(c) for c in classes]
    expected = {
        "asl": [1, 42, 168, 224, 192, 192, 7, 42, 224, 84, 168],
        "pg": [1, 84, 84, 216, 252, 63, 252, 56, 168, 168, 168],
        "pgl": [1, 30, 15, 24, 10, 20, 20],
        "psl": [1, 15, 12, 12, 20],
    }
    need(sizes == expected[name], "ordered class sizes")
    trace, constant = {"pg": (-1, -1), "asl": (-1, -2), "psl": (1, 1), "pgl": (0, 0)}[name]

    def multiply(x, y):
        return qmul(x, y, trace, constant)

    def star(x):
        a, b = x
        return (a + trace * b, -b) if name in ("asl", "pg") else x

    def parse(line):
        special = {"z": (0, 1), "Z": (trace, -1)}
        return tuple(special[t] if t in special else (int(t), 0) for t in line.split())

    one = tuple((1, 0) for c in classes)
    table = [one]
    if name == "asl":
        table += [
            parse(s)
            for s in (
                "3 -1 1 0 z Z 3 -1 0 -1 1",
                "3 -1 1 0 Z z 3 -1 0 -1 1",
                "6 2 0 0 -1 -1 6 2 0 2 0",
                "7 3 1 1 0 0 -1 -1 -1 -1 -1",
                "7 -1 -1 1 0 0 7 -1 1 -1 -1",
                "7 -1 -1 1 0 0 -1 3 -1 -1 1",
                "8 0 0 -1 1 1 8 0 -1 0 0",
                "14 2 0 -1 0 0 -2 2 1 -2 0",
                "21 1 -1 0 0 0 -3 -3 0 1 1",
                "21 -3 1 0 0 0 -3 1 0 1 -1",
            )
        ]
    elif name == "pg":
        roots = ((1, 0), (0, 1), (-1, -1))
        xi = tuple(roots[group[c[0]]] for c in classes)
        need(all(all(group[g] == group[c[0]] for g in c) for c in classes), "Frobenius classes")
        xibar = tuple(map(star, xi))
        table += [xi, xibar]
        for line in ("7 1 1 0 -1 -1 -1 -2 1 1 1", "8 2 2 1 0 0 0 -1 -1 -1 -1"):
            base = parse(line)
            table += [
                tuple(multiply(x, y) for x, y in zip(base, twist)) for twist in (one, xi, xibar)
            ]
        table += [parse(s) for s in ("21 0 0 0 0 -3 0 3 0 0 0", "27 0 0 -1 0 3 0 0 0 0 0")]
    elif name == "pgl":
        table += [
            parse(s)
            for s in (
                "1 -1 1 1 -1 1 -1",
                "4 0 0 -1 2 1 -1",
                "4 0 0 -1 -2 1 1",
                "5 1 1 0 -1 -1 -1",
                "5 -1 1 0 1 -1 1",
                "6 0 -2 1 0 0 0",
            )
        ]
        need(
            all(table[1][index[g]] == ((-1) ** j, 0) for g, j in group.items()), "determinant sign"
        )
    else:
        table += [parse(s) for s in ("3 -1 Z z 0", "3 -1 z Z 0", "4 0 -1 -1 1", "5 1 0 0 -1")]

    count = len(classes)
    need(len(table) == count and all(len(row) == count for row in table), "complete square table")
    structure = [[[0] * count for c in classes] for b in classes]
    for k, c in enumerate(classes):
        rep = c[0]
        for g, i in index.items():
            j = index[rep.translate(translation(inverse(g)))]
            structure[i][j][k] += 1
    for u, row in enumerate(table):
        d = row[0][0]
        need(row[0] == (d, 0) and d > 0, "positive degree")
        for i, x in enumerate(row):
            need(star(x) == row[index[inverse(classes[i][0])]], "inverse class value")
            for j, y in enumerate(row):
                a, b = multiply(x, y)
                coeff = [d * v * s for v, s in zip(structure[i][j], sizes)]
                need(
                    (a * sizes[i] * sizes[j], b * sizes[i] * sizes[j])
                    == tuple(sum(v * z[h] for v, z in zip(coeff, row)) for h in (0, 1)),
                    "class algebra product",
                )
        for v, other in enumerate(table):
            products = [multiply(x, star(y)) for x, y in zip(row, other)]
            need(
                tuple(sum(s * z[h] for s, z in zip(sizes, products)) for h in (0, 1))
                == (len(group) * int(u == v), 0),
                "row orthogonality",
            )
    for i in range(count):
        for j in range(count):
            terms = [multiply(r[i], star(r[j])) for r in table]
            need(
                tuple(sum(z[h] for z in terms) for h in (0, 1))
                == (len(group) // sizes[i] if i == j else 0, 0),
                "column orthogonality",
            )
    need(sum(row[0][0] ** 2 for row in table) == len(group), "degree squares")
    return classes, index, table


def absolute_profile(name, row):
    d = row[0][0]
    weights = []
    for a, b in row:
        if b == 0:
            w = Q(abs(a), d)
        elif name == "asl":
            need(
                a * a - a * b + 2 * b * b == 2 and d == 3 and 17**2 * 9 > 2 * 36**2,
                "sqrt(2) bound",
            )
            w = Q(17, 36)
        elif name == "psl":
            need(d == 3 and (a, b) in ((0, 1), (1, -1)) and 7**2 > 5 * 3**2, "golden bounds")
            w = Q(5 if b == 1 else 2, 9)
        else:
            norm = a * a - a * b + b * b
            root = isqrt(norm)
            need(root * root == norm, "Eisenstein modulus")
            w = Q(root, d)
        weights.append(w)
    return weights


def combine_terms(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            out[i + j] += x * y
    return out


def delta(src, dst):
    return sum((j - i) << (8 * i) for i, j in zip(src, dst))


@lru_cache(None)
def tile_terms(tile, vertices):
    if tile == "1":
        return {0: Q(1)}
    if tile == "2":
        a, b = vertices
        return {delta((a, b), (b, a)): Q(1)}
    if tile == "3":
        a, b, c = vertices
        return {
            delta((a, b), (b, a)): Q(1, 4),
            delta((b, c), (c, b)): Q(1, 4),
            delta(vertices, (b, c, a)): Q(1, 4),
            delta(vertices, (c, a, b)): Q(1, 4),
        }
    need((tile, len(vertices)) in (("T", 3), ("Q", 4)), "cycle minor")
    return {
        delta(vertices, p): Q(1, 4 if tile == "T" else 8)
        for p in permutations(vertices)
        if p != vertices
    }


def edge_cost(pattern):
    return sum(int(t) - 1 for t in pattern)


@lru_cache(None)
def pattern_terms(cycle, pattern):
    if pattern in ("T", "Q"):
        return tile_terms(pattern, cycle)
    need(
        set(pattern) <= set("123")
        and sum(map(int, pattern)) == len(cycle)
        and edge_cost(pattern) > 0,
        "forest tiling",
    )
    out = Counter()
    for i in range(len(cycle)):
        v = cycle[i:] + cycle[:i]
        terms = {0: Q(1)}
        for tile in pattern:
            k = int(tile)
            terms = combine_terms(terms, tile_terms(tile, v[:k]))
            v = v[k:]
        out.update(terms)
    return {k: x / len(cycle) for k, x in out.items()}


@lru_cache(None)
def cycle_bound(cycle, recipe):
    if recipe in ("T", "Q"):
        return pattern_terms(cycle, recipe)
    words = recipe.split("|")
    cap = Q(len(cycle), 2)
    costs = [edge_cost(w) for w in words]
    if len(words) == 1:
        need(costs[0] <= cap, "single pattern marginals")
        weights = [Q(1)]
    else:
        need(len(words) == 2 and costs[0] < cap < costs[1], "mixed pattern marginals")
        w = (cap - costs[0]) / (costs[1] - costs[0])
        weights = [1 - w, w]
    out = Counter()
    for word, weight in zip(words, weights):
        for p, x in pattern_terms(cycle, word).items():
            out[p] += weight * x
    return out


def route_terms(rep, recipes):
    cs = cycles(rep)
    need(len(cs) == len(recipes), "routing one factor per cycle")
    terms = {0: Q(1)}
    for cyc, recipe in zip(cs, recipes):
        terms = combine_terms(terms, cycle_bound(cyc, recipe))
    return terms


def route_row(space, o, recipes):
    row = [Q(0)] * space.real
    for d, x in route_terms(space.reps[o], recipes).items():
        s = space.lookup[key(space.points) + d]
        row[max(s, ~s)] += x
    need(row[0] == 0, "routing identity coordinate")
    return tuple(row)


def decode_word(word, m):
    if word in (".", "*"):
        return (int(word == "*"),) * m
    need(len(word) == m and all("A" <= c <= "Y" for c in word), "matching word")
    return tuple(ord(c) - ord("M") for c in word)


Exchange = namedtuple("Exchange", "kind b c k e f a h")


def decode_exchange(space, spec):
    kind, bs, cs, k, e, f, aw, bw = spec
    b, c = tuple(map(int, bs)), tuple(map(int, cs))
    need(
        b == tuple(sorted(set(b)))
        and c == tuple(sorted(set(c)))
        and not set(b) & set(c)
        and set(b + c) <= set(space.points)
        and 1 <= k <= min(len(b), len(c)),
        "exchange support",
    )
    need(
        (kind == "x" and e in (0, 1) and f in (0, 1)) or (kind == "u" and (e, f) == (-1, 0)),
        "exchange symmetry",
    )
    m = len(ordered_states(b, c, k)) if kind == "u" else len(matchings(b, c, k))
    return Exchange(kind, b, c, k, e, f, decode_word(aw, m), decode_word(bw, m))


def unpack_signed(z, width, n):
    base, half = 1 << width, 1 << (width - 1)
    values = []
    for i in range(n):
        digit = (z + half) % base - half
        values.append(digit)
        z = (z - digit) >> width
    need(z == 0, "packed row overflow")
    return values


def exchange_rows(space, specs, hermitian):
    # Positional integer packing evaluates many formal coefficients in parallel.
    # The absolute sum bound prevents carries, including for alternating tensors.
    dim = space.dim if hermitian else space.real
    result = {}
    splits = defaultdict(lambda: defaultdict(list))
    for spec in specs:
        x = decode_exchange(space, spec)
        need(hermitian or not any(x.h), "imaginary coefficient in real basis")
        splits[x.kind, x.b, x.c][x.k, x.e, x.f].append((spec, x))
    for (kind, b, c), cases in splits.items():
        mx = max(
            max(map(abs, w)) for entries in cases.values() for _, x in entries for w in (x.a, x.h)
        )
        multiplicity = factorial(len(b)) * factorial(len(c)) if kind == "u" else 1
        width = (32 * factorial(space.n) * multiplicity * max(1, mx) ** 2).bit_length()
        powers = [1 << (width * i) for i in range(dim)]
        orient = [powers[space.real + j] if hermitian and j >= 0 else 0 for j in space.pairs]
        buckets = defaultdict(list)
        for (k, e, f), entries in cases.items():
            m = len(entries[0][1].a)
            buckets[k].append(
                (e, f, m, [0] * (m * m), [0] * (m * m) if hermitian else None, entries)
            )
        if kind == "x":
            terms = split_terms(space, b, c, buckets)
        else:
            terms = (
                (k, i, j, s, t, o)
                for k in buckets
                for i, j, s, t, o in ordered_terms(space, b, c, k)
            )
        for k, i, j, s, t, ori in terms:
            o = ori if ori >= 0 else ~ori
            rp = powers[o]
            ip = orient[o] if ori >= 0 else -orient[o]
            for e, f, m, real, imag, _ in buckets[k]:
                idx = i * m + j
                sign = (s if e == 1 else 1) * (t if f else 1)
                real[idx] += sign * rp
                if imag is not None and i != j:
                    imag[idx] += sign * ip
        for configs in buckets.values():
            for _, _, m, real, imag, entries in configs:
                for spec, x in entries:
                    a, h = x.a, x.h
                    packed = 0
                    for i, (u, v) in enumerate(zip(a, h)):
                        if not (u or v):
                            continue
                        idx = i * m + i
                        packed += real[idx] * (u * u + v * v - u * v)
                        for j in range(i + 1, m):
                            idx += 1
                            packed += real[idx] * ((2 * u - v) * a[j] + (2 * v - u) * h[j])
                            if imag is not None:
                                packed -= imag[idx] * (u * h[j] - v * a[j])
                    row = unpack_signed(packed, width, dim)
                    divisor = gcd(*row)
                    need(divisor > 0 and row[0] == 0, "exchange primitive row")
                    result[spec] = (tuple(v // divisor for v in row), divisor)
    return result


def signed_target(space, group, index, char, slope, hermitian):
    dim = space.dim if hermitian else space.real
    target = [slope * size if i else Q(0) for i, size in enumerate(space.sizes)] + [Q(0)] * (
        dim - space.real
    )
    for p in group:
        if p == space.points:
            continue
        ori = space.lookup[key(p)]
        o = max(ori, ~ori)
        a, b = char[index[p]]
        need(not b or hermitian, "nonreal signed target")
        target[o] -= Q(2 * a - b, 2)
        if b:
            need(space.pairs[o] >= 0, "nonreal class orientation")
            target[space.real + space.pairs[o]] += Q(b if ori >= 0 else -b, 2)
    return tuple(target)


def raw_row(space, spec, exchanges, hermitian):
    if spec[0] in ("x", "u"):
        return exchanges[spec][0]
    if spec[0] == "c":
        r = central_row(space, spec[1])
    elif spec[0] == "i":
        i = spec[1]
        need(
            0 < i < space.real and all(len(c) == 2 for c in cycles(space.reps[i])), "involution row"
        )
        r = tuple(int(j == i) for j in range(space.real))
    else:
        need(spec[0] == "r", "row type")
        r = route_row(space, spec[1], spec[2])
    return r + (0,) * (space.dim - space.real) if hermitian else r


def form_system(name, space, group, index, table, mode, ids, slope, specs, rows, hermitian):
    need(0 < slope < 1 and len(set(specs)) == len(specs), "slope and distinct basis columns")
    char = table[ids[0]]
    if mode == "signed":
        need(char[0] == (1, 0) and all(s[0] != "r" for s in specs), "signed system")
        if len(ids) > 1:
            need(
                name == "pg"
                and ids == (1, 2)
                and all((a - b, -b) == v for (a, b), v in zip(char, table[2])),
                "conjugate cubic pair",
            )
        return (
            [rows[s] for s in specs],
            signed_target(space, group, index, char, slope, hermitian),
            {},
        )
    need(mode == "absolute", "certificate mode")
    profile = absolute_profile(name, char)
    need(all(absolute_profile(name, table[i]) == profile for i in ids), "shared absolute profile")
    mass = {}
    for g in group:
        o = space.real_id(g)
        if o and profile[index[g]]:
            mass[o] = mass.get(o, 0) + profile[index[g]]
    need(
        all(
            mass.get(o, 0) == space.sizes[o] * profile[index[g]]
            for o, g in enumerate(space.reps)
            if o and g in group
        ),
        "weights under inversion",
    )
    orbits = sorted(mass)
    target = tuple(slope * size if j else Q(0) for j, size in enumerate(space.sizes))
    target += tuple(mass[o] for o in orbits)
    cols = []
    for s in specs:
        need(s[0] != "r" or s[1] in mass, "routing budget index")
        cols.append(rows[s] + tuple(int(s[0] == "r" and s[1] == o) for o in orbits))
    return cols, target, mass


def independent_equations(columns, prime):
    """Select an invertible subsystem and construct its inverse modulo prime."""
    n = len(columns)
    m = len(columns[0])
    # Reduce the transpose, selecting coordinate pivots. The augmented transform
    # E satisfies E C_selected^T = I, hence E^T is the required inverse.
    a = [
        [int(x) % prime for x in col] + [int(i == j) for j in range(n)]
        for i, col in enumerate(columns)
    ]
    pivots = []
    for h in range(m):
        i = len(pivots)
        p = next((j for j in range(i, n) if a[j][h]), None)
        if p is None:
            continue
        a[i], a[p] = a[p], a[i]
        inv = pow(a[i][h], -1, prime)
        tail = [v * inv % prime for v in a[i][h + 1 :]]
        a[i][h:] = [1] + tail
        for j, row in enumerate(a):
            if j != i and row[h]:
                lead = row[h]
                row[h:] = [0] + [(v - lead * w) % prime for v, w in zip(row[h + 1 :], tail)]
        pivots.append(h)
        if len(pivots) == n:
            return pivots, list(zip(*(row[m:] for row in a)))
    return None


def rational_reconstruct(residue, modulus):
    limit = isqrt(modulus // 2)
    r, s = modulus, residue
    a, b = 0, 1
    while s > limit:
        q, rnew = divmod(r, s)
        r, s = s, rnew
        a, b = b, a - q * b
    if b == 0 or abs(b) > limit:
        return None
    result = Q(s, b)
    return result if (result.numerator - residue * result.denominator) % modulus == 0 else None


def packed_dotter(matrix, digit_bound):
    """Integer dot products with a bounded nonnegative vector, using Kronecker substitution."""
    off = max(0, -min(min(row) for row in matrix))
    n = len(matrix[0])
    peak = off + max(max(row) for row in matrix)
    bound = max(digit_bound, peak, peak * digit_bound * n)
    width = max(1, (bound.bit_length() + 7) // 8)
    mask = (1 << (8 * width)) - 1
    shift = 8 * width * (n - 1)
    packed = [
        int.from_bytes(b"".join(int(x + off).to_bytes(width, "little") for x in row), "little")
        for row in matrix
    ]

    def apply(digits):
        v = int.from_bytes(
            b"".join(int(x).to_bytes(width, "little") for x in reversed(digits)), "little"
        )
        correction = off * sum(digits)
        return [((r * v >> shift) & mask) - correction for r in packed]

    return apply


def solve_basis(rows, target, denominator_hint=0):
    """Exact rational solve, with a modular nonsingularity witness and a full Fraction residual."""
    n = len(rows)
    need(n and len(target) >= n and all(len(r) == len(target) for r in rows), "basis dimensions")
    scales = [lcm(*(v.denominator for v in row)) for row in rows]
    columns = [[int(v * d) for v in row] for row, d in zip(rows, scales)]
    tden = lcm(*(v.denominator for v in target))
    rhs = [int(v * tden) for v in target]
    for prime in (65521, 65519, 65497, 65479, 65449, 65447):
        inverse_data = independent_equations(columns, prime)
        if inverse_data is not None:
            break
    need(inverse_data is not None, "dependent certificate columns")
    pivots, mod_inverse = inverse_data
    square = [tuple(col[i] for col in columns) for i in pivots]
    system_rhs = [rhs[i] for i in pivots]
    apply_inverse = packed_dotter(mod_inverse, prime - 1)
    apply_matrix = packed_dotter(square, prime - 1)
    den = denominator_hint or 1
    residual = [v * den for v in system_rhs]
    residues = [0] * n
    modulus = 1
    for iteration in range(2048):
        digits = [v % prime for v in apply_inverse([t % prime for t in residual])]
        correction = apply_matrix(digits)
        # Use centered digits with a known denominator so negative integers terminate as well.
        if denominator_hint:
            balanced = [x if x <= prime // 2 else x - prime for x in digits]
            if balanced != digits:
                lift = apply_matrix([int(a != b) for a, b in zip(balanced, digits)])
                correction = [c - prime * v for c, v in zip(correction, lift)]
            digits = balanced
        differences = [a - b for a, b in zip(residual, correction)]
        need(all(v % prime == 0 for v in differences), "exact p-adic division")
        residual = [v // prime for v in differences]
        residues = [a + modulus * b for a, b in zip(residues, digits)]
        modulus *= prime
        if denominator_hint and not any(residual):
            solution = [Q(x, den) for x in residues]
            break
        if not denominator_hint and iteration % 4 == 0:
            trial = [rational_reconstruct(x, modulus) for x in residues]
            if all(x is not None for x in trial):
                common = lcm(*(x.denominator for x in trial))
                nums = [int(x * common) for x in trial]
                if all(
                    sum(a * b for a, b in zip(row, nums)) == v * common
                    for row, v in zip(square, system_rhs)
                ):
                    solution = trial
                    break
    else:
        raise ArithmeticError("rational lifting did not terminate")
    weights = [x * scale / tden for x, scale in zip(solution, scales)]
    need(all(x > 0 for x in weights), "positive exact multipliers")
    # The identity coordinate, dependent equations and routing budgets are included.
    common = lcm(*(x.denominator for x in weights))
    nums = [int(x * common) for x in weights]
    for j, v in enumerate(target):
        value = Q(sum(c[j] * w for c, w in zip(rows, nums) if c[j]), common)
        need(value == v, "nonzero exact residual at coordinate " + str(j))
    return weights, lcm(*(x.denominator for x in solution))


def zmul(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c - b * d


def zstar(z):
    a, b = z
    return a - b, -b


def zsum(values):
    a = b = 0
    for c, d in values:
        a += c
        b += d
    return a, b


def zabs(z):
    a, b = z
    norm = a * a - a * b + b * b
    r = isqrt(norm)
    need(r * r == norm, "integral modulus on the test Gram")
    return r


def exact_gram(n, group, name):
    degree = {"pg": 9, "asl": 7, "pgl": 5, "psl": 5}[name]
    g = next(
        g
        for g in sorted(group)
        if list(map(len, cycles(g))) == [degree] and (name != "pg" or group[g] == 1)
    )
    cyc = cycles(g)[0]
    # Private unit coordinates form I. Each further coordinate joins two neighbors.
    v = [[(int(i == j), 0) for j in range(n)] + [(0, 0)] * degree for i in range(n)]
    for k, i in enumerate(cyc):
        j = cyc[(k + 1) % degree]
        v[i][n + k] = (1, 0)
        v[j][n + k] = (0, 2) if k == 0 else (1 + k % 2, 0)
    a = [[zsum(zmul(zstar(x), y) for x, y in zip(u, w)) for w in v] for u in v]
    need(all(a[i][i][1] == 0 and a[i][i][0] > 0 for i in range(n)), "positive diagonal")
    return a, g


def permanent_dp(a):
    n = len(a)
    dp = [(0, 0)] * (1 << n)
    dp[0] = (1, 0)
    for mask in range(1, 1 << n):
        row = mask.bit_count() - 1
        dp[mask] = zsum(zmul(a[row][j], dp[mask ^ (1 << j)]) for j in range(n) if mask & (1 << j))
    return dp[-1]


def supported_monomials(a):
    n = len(a)
    out = {}

    def extend(p, used, z):
        if len(p) == n:
            out[bytes(p)] = z
            return
        for j, entry in enumerate(a[len(p)]):
            if j not in used and entry != (0, 0):
                extend(p + [j], used | {j}, zmul(z, entry))

    extend([], set(), (1, 0))
    return out


class GramTest:
    def __init__(self, name, space, group, hermitian):
        self.space, self.group = space, group
        self.a, witness = exact_gram(space.n, group, name)
        self.mons = supported_monomials(self.a)
        self.diagonal = self.mons[space.points][0]
        self.permanent, self_imag = permanent_dp(self.a)
        need(self_imag == 0 and zsum(self.mons.values()) == (self.permanent, 0), "direct permanent")
        need(self.mons[witness][1] != 0 and self.permanent > self.diagonal, "nonreal cycle test")
        self.by_shape = defaultdict(list)
        real = [0] * space.real
        imag = [0] * (space.dim - space.real)
        self.abs_sums = [0] * space.real
        # Independent relabeling sums. This calculation never uses the orbit
        # index to decide where a conjugated monomial is sent.
        self.hits = {}
        conjugators = [(inverse(g), translation(g)) for g in group]
        for p, (x, y) in self.mons.items():
            self.by_shape[shape(p)].append((x, y))
            ori = space.lookup[key(p)]
            o = max(ori, ~ori)
            real[o] += 2 * x - y
            if ori >= 0 and space.pairs[o] >= 0:
                imag[space.pairs[o]] += 3 * y
            self.abs_sums[o] += zabs((x, y))
            pt = translation(p)
            for h, gt in conjugators:
                q = h.translate(pt).translate(gt)
                u, v = self.hits.get(q, (0, 0))
                self.hits[q] = (u + x, v + y)
        self.coords = [Q(x, 2 * s) for x, s in zip(real, space.sizes)]
        if hermitian:
            self.coords.extend(
                Q(imag[j], space.sizes[o]) for o, j in enumerate(space.pairs) if j >= 0
            )
        self.shape_sums = {}
        for sh, items in self.by_shape.items():
            x, y = zsum(items)
            need(y == 0, "real sum on cycle type")
            self.shape_sums[sh] = x

    def direct_exchange_values(self, specs, exchanges):
        # Reverse lookup from a supported permutation to its matching pair.
        # For ordered tensors its action determines the second state from the first.
        cases = defaultdict(lambda: defaultdict(list))
        for spec in specs:
            x = decode_exchange(self.space, spec)
            cases[x.kind, x.b, x.c][x.k, x.e, x.f].append((spec, x))
        values = {}
        for (kind, b, c), configs in cases.items():
            support = set(b + c)
            outer = [i for i in self.space.points if i not in support]
            indices, by_match = {}, {}
            kernels = {cfg: {} for cfg in configs}
            for k, _, _ in configs:
                if k in indices:
                    continue
                if kind == "x":
                    indices[k] = {m: i for i, m in enumerate(matchings(b, c, k))}
                else:
                    states = ordered_states(b, c, k)
                    indices[k] = {s: i for i, s in enumerate(states)}
                    by_match[k] = defaultdict(list)
                    for i, (m, u, v) in enumerate(states):
                        by_match[k][m].append((i, u, v))
            for p, (h0, h1) in self.hits.items():
                if any(p[i] != i for i in outer):
                    continue
                left = tuple((i, p[i]) for i in b if p[i] in c)
                k = len(left)
                if k not in indices:
                    continue
                right = tuple(sorted((p[i], i) for i in c if p[i] in b))
                index = indices[k]
                s = parity(tuple(p[i] for i in b if p[i] in b))
                t = parity(tuple(p[i] for i in c if p[i] in c))
                if kind == "x":
                    pairs = [(index[left], index[right])]
                else:
                    inv = inverse(p)
                    pairs = [
                        (i, index[right, tuple(p[l] for l in u), tuple(inv[l] for l in v)])
                        for i, u, v in by_match[k][left]
                    ]
                z0, z1 = self.mons.get(p, (0, 0))
                for i, j in pairs:
                    if i > j:
                        continue
                    for cfg, kernel in kernels.items():
                        kk, e, f = cfg
                        if kk != k:
                            continue
                        sign = (s if e == 1 else 1) * (t if f else 1)
                        block = kernel.setdefault((i, j), [0, 0, 0, 0])
                        block[0] += sign * h0
                        block[1] += sign * h1
                        block[2] += sign * z0
                        block[3] += sign * z1
            for cfg, entries in configs.items():
                for spec, x in entries:
                    total = raw = 0
                    for (i, j), (u, v, s, t) in kernels[cfg].items():
                        a, bw = zmul(zstar((x.a[i], x.h[i])), (x.a[j], x.h[j]))
                        if i == j:
                            need(v == t == bw == 0, "Hermitian kernel diagonal")
                            total += a * u
                            raw += a * s
                        else:
                            total += (2 * a - bw) * u - (a + bw) * v
                            raw += (2 * a - bw) * s - (a + bw) * t
                    need(raw >= 0 and total >= 0, "direct exchange norm (raw and averaged)")
                    values[spec] = Q(total, len(self.group) * exchanges[spec][1])
        return values

    def routing_evaluator(self):
        a = self.a
        diag = [a[i][i][0] for i in self.space.points]

        @lru_cache(None)
        def tile(word, v):
            if word == "1":
                return Q(1)
            if word in ("T", "Q"):
                p, im = permanent_dp([[a[i][j] for j in v] for i in v])
                need(im == 0, "principal minor permanent")
                return (Q(p, prod(diag[i] for i in v)) - 1) / (4 if word == "T" else 8)
            i, j = v[:2]
            x = Q(zabs(a[i][j]) ** 2, diag[i] * diag[j])
            if word == "2":
                return x
            k = v[2]
            y = Q(zabs(a[j][k]) ** 2, diag[j] * diag[k])
            u, w = zmul(zmul(a[i][j], a[j][k]), a[k][i])
            return (x + y + Q(2 * u - w, diag[i] * diag[j] * diag[k])) / 4

        @lru_cache(None)
        def cycle_value(v, recipe):
            if recipe in ("T", "Q"):
                return tile(recipe, tuple(sorted(v)))
            words = recipe.split("|")
            weights = [Q(1)]
            if len(words) == 2:
                w = (Q(len(v), 2) - edge_cost(words[0])) / (
                    edge_cost(words[1]) - edge_cost(words[0])
                )
                weights = [1 - w, w]
            total = Q(0)
            for pattern, weight in zip(words, weights):
                for offset in range(len(v)):
                    rot = v[offset:] + v[:offset]
                    value = Q(1)
                    for t in pattern:
                        k = int(t)
                        value *= tile(t, rot[:k])
                        if not value:
                            break
                        rot = rot[k:]
                    total += weight * value
            return total / len(v)

        def evaluate(spec):
            _, o, recipes = spec
            cs = cycles(self.space.reps[o])
            counts = Counter()
            for g in self.group:
                placed = []
                for cyc in cs:
                    v = tuple(g[i] for i in cyc)
                    i = v.index(min(v))
                    placed.append(v[i:] + v[:i])
                counts[tuple(placed)] += 1
            total = Q(0)
            for placed, count in counts.items():
                value = prod(cycle_value(v, r) for v, r in zip(placed, recipes))
                direct = prod(
                    zabs(a[i][v[(j + 1) % len(v)]]) for v in placed for j, i in enumerate(v)
                )
                denom = prod(diag[i] for v in placed for i in v)
                need(value >= Q(direct, denom), "direct routed majorant")
                total += count * value
            return total * self.diagonal / len(self.group)

        return evaluate

    def row_values(self, specs, rows, exchanges):
        values = self.direct_exchange_values(exchanges, exchanges)
        evaluate = self.routing_evaluator()
        for s in specs:
            row = rows[s]
            if s[0] == "r":
                values[s] = evaluate(s)
            elif s[0] == "c":
                poly = atom(s[1])
                j = next(i for i, c in enumerate(row) if c)
                sh = shape(self.space.reps[j])
                scale = Q(poly[sh] * self.space.sizes[j], class_size(sh) * row[j])
                values[s] = (
                    sum(Q(poly.get(t, 0) * v, class_size(t)) for t, v in self.shape_sums.items())
                    / scale
                )
            elif s[0] == "i":
                p = self.space.reps[s[1]]
                a, b = self.hits.get(p, (0, 0))
                need(b == 0, "involution monomial")
                values[s] = Q(a, len(self.group))
            need(
                values[s] >= 0 and values[s] == sum(c * v for c, v in zip(row, self.coords) if c),
                "independent Gram row " + str(s[:2]),
            )
        return values

    def check_identity(self, mode, ids, slope, specs, weights, values, mass, index, table):
        lhs = slope * (self.permanent - self.diagonal)
        rhs = sum(w * values[s] for w, s in zip(weights, specs))
        if mode == "signed":

            def direct(i, conjugated=False):
                return zsum(
                    zmul(table[i][index[g]], zstar(z) if conjugated else z)
                    for g, z in self.mons.items()
                    if g in index
                )

            value, imag = direct(ids[0])
            need(imag == 0, "direct character value")
            lhs -= value - self.diagonal
            if len(ids) == 2:
                other = direct(ids[1])
                need(
                    other == direct(ids[0], True) and other != (value, 0),
                    "cubic conjugate Gram values",
                )
        else:
            absolute = sum(w * self.abs_sums[o] / self.space.sizes[o] for o, w in mass.items())
            routed = sum(w * values[s] for s, w in zip(specs, weights) if s[0] == "r")
            need(lhs >= routed >= absolute, "direct weighted absolute sum")
        need(lhs == rhs, "full independent Gram polynomial identity")


def nonnegative_radical(a, b, radicand):
    if b == 0:
        return a >= 0
    if a >= 0:
        return b >= 0 or a * a >= radicand * b * b
    return b > 0 and radicand * b * b >= a * a


class DenseGram:
    """A second, full-support Gram. Evaluate every actual character, including quadratic values."""

    def __init__(self, name, space, group, classes, hermitian):
        n = space.n
        edges = list(combinations(space.points, 2))
        units = ((1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1))
        vectors = [
            [(int(i == j), 0) for j in space.points] + [(0, 0)] * len(edges) for i in space.points
        ]
        word = {
            6: "RRPDGKQIRDFDRQD",
            8: "BCGDMPALKELNQBFMGROPCMCARQNO",
            9: "IDADMJOFNQBIEMQBMAMPBJCLLHNFACGBEICA",
        }[n]
        need(len(word) == len(edges), "one Gram entry per unordered pair")
        for h, ((i, j), letter) in enumerate(zip(edges, word), n):
            amplitude, phase = divmod(ord(letter) - ord("A"), 6)
            x, y = units[phase]
            scale = 1 + amplitude
            vectors[i][h] = (1, 0)
            vectors[j][h] = (scale * x, scale * y)
        a = [[zsum(zmul(zstar(x), y) for x, y in zip(u, v)) for v in vectors] for u in vectors]
        self.name = name
        self.p, im = permanent_dp(a)
        self.d = prod(a[i][i][0] for i in space.points)
        need(im == 0 and self.p > self.d, "dense permanent")
        # Accumulate all n! monomials without storing them. Each row of A is
        # multiplied once on a prefix of a permutation.
        real = [0] * space.real
        imag = [0] * (space.dim - space.real)
        total = 0

        def extend(i, remaining, code, x, y):
            nonlocal total
            if not remaining:
                ori = space.lookup[code]
                o = max(ori, ~ori)
                real[o] += 2 * x - y
                if ori >= 0 and space.pairs[o] >= 0:
                    imag[space.pairs[o]] += 3 * y
                total += 1
                return
            for j in remaining:
                u, v = a[i][j]
                extend(
                    i + 1,
                    remaining - {j},
                    code + (j << (8 * i)),
                    x * u - y * v,
                    x * v + y * (u - v),
                )

        extend(0, set(space.points), 0, 1, 0)
        need(total == factorial(n) and sum(real) == 2 * self.p, "dense permutation sum")
        self.coords = [Q(x, 2 * s) for x, s in zip(real, space.sizes)]
        if hermitian:
            self.coords.extend(
                Q(imag[j], space.sizes[o]) for o, j in enumerate(space.pairs) if j >= 0
            )
        self.class_values = []
        self.absolute = []
        for cls in classes:
            terms = []
            for g in cls:
                z = (1, 0)
                for i, j in enumerate(g):
                    z = zmul(z, a[i][j])
                terms.append(z)
            self.class_values.append(zsum(terms))
            self.absolute.append(sum(map(zabs, terms)))
        if name == "pg":
            need(
                all(z[1] != 0 for cls, z in zip(classes, self.class_values) if group[cls[0]]),
                "nonzero dense imaginary sum on every outer class",
            )

    def true_value(self, char):
        # Return the real value as a+b*sqrt(r), checking reality in the ambient field.
        x, y = zsum((c * u, c * v) for (c, _), (u, v) in zip(char, self.class_values))
        s, t = zsum((c * u, c * v) for (_, c), (u, v) in zip(char, self.class_values))
        if self.name == "pg":
            # (x+y*w)+w*(s+t*w)
            need(y + s - t == 0, "Eisenstein immanant reality")
            return Q(x - t), 0, 1
        if self.name == "asl":
            need(2 * s == t and 2 * y == t, "biquadratic immanant reality")
            return Q(2 * x - y, 2), Q(-t, 4), 21
        need(y == t == 0, "real quadratic immanant reality")
        return x + Q(s, 2), Q(s, 2), 5

    def check(self, mode, ids, slope, specs, weights, values, table):
        bound = self.d + slope * (self.p - self.d)
        for i in ids:
            char = table[i]
            a, b, r = self.true_value(char)
            need(nonnegative_radical(bound * char[0][0] - a, -b, r), "actual dense immanant")
        gap = slope * (self.p - self.d)
        if mode == "signed":
            a, b, _ = self.true_value(table[ids[0]])
            need(b == 0, "rational signed Gram value")
            gap -= a - self.d
        else:
            profile = absolute_profile(self.name, table[ids[0]])
            total = sum(w * x for w, x in zip(profile, self.absolute)) - self.d
            routed = sum(w * values[s] for s, w in zip(specs, weights) if s[0] == "r")
            need(routed >= total, "dense routed absolute bound")
        need(gap == sum(w * values[s] for s, w in zip(specs, weights)), "dense Gram identity")


def verify_group(name, section, specs, records):
    group = permutation_group(name)
    check_group_law(name, group)
    space = Orbits(group)
    expected_real = {"asl": 64, "pg": 201, "pgl": 19, "psl": 23}
    need(
        space.real == expected_real[name] and (name != "pg" or space.dim == 283), "orbit dimensions"
    )
    classes, index, table = character_table(name, group)
    hermitian = section == "cubic"
    expected_ids = (
        ({1, 2} if hermitian else set(range(11)) - {1, 2})
        if name == "pg"
        else set(range(len(classes)))
    )
    need({i for _, ids, _, _, _ in records for i in ids} == expected_ids, "character coverage")
    need(
        len(specs) == len(set(specs))
        and {i for _, _, _, inds, _ in records for i in inds} == set(range(len(specs))),
        "row dictionary coverage",
    )
    exchanges = exchange_rows(space, (s for s in specs if s[0] in ("x", "u")), hermitian)
    rows = {s: raw_row(space, s, exchanges, hermitian) for s in specs}
    gram = GramTest(name, space, group, hermitian)
    evaluated = gram.row_values(specs, rows, exchanges)
    dense = DenseGram(name, space, group, classes, hermitian)
    dense_values = {
        s: sum(c * v for c, v in zip(row, dense.coords) if c) for s, row in rows.items()
    }
    need(min(dense_values.values()) >= 0, "dense Gram row nonnegativity")
    label = {"pg": "PGammaL(2,8)", "asl": "ASL(3,2)", "pgl": "PGL(2,5)", "psl": "PSL(2,5)"}[name]
    print(f"{label} |G|={len(group)}  classes={len(classes)}  coordinates={len(gram.coords)}")
    for mode, ids, q, inds, den_text in records:
        den = int(den_text)
        need(den > 0, "positive denominator")
        slope = Q(q)
        basis = tuple(specs[i] for i in inds)
        cols, target, mass = form_system(
            name, space, group, index, table, mode, ids, slope, basis, rows, hermitian
        )
        weights, recovered = solve_basis(cols, target, den)
        need(den == recovered, "least common denominator of the lifted solution")
        gram.check_identity(mode, ids, slope, basis, weights, evaluated, mass, index, table)
        dense.check(mode, ids, slope, basis, weights, dense_values, table)
        indices = ",".join(map(str, ids))
        print(f"  chi[{indices}] {mode}  slope {slope}  rows {len(basis)}  residual 0")
    if hermitian:
        d1 = dense.true_value(table[1])[0]
        d2 = dense.true_value(table[2])[0]
        need(d1 != d2, "distinct dense cubic values")
        print(f"    Cubic values {d1}, {d2} on the dense Gram with permanent {dense.p}.")
    print(
        f"  Direct Eisenstein Gram identities and nonnegativity passed for {len(specs)} distinct rows."
    )


PG_ROWS = (
    ('c', 'D3*D2*D2*L2.1'),
    ('c', 'D3*D3*F3.1'),
    ('c', 'D3*F3.1*F3.1'),
    ('c', 'D3*F3.1*S3.1'),
    ('c', 'D4*F3.1*D2'),
    ('c', 'D4*F3.1*L2.1'),
    ('c', 'D4*F4.1*I1'),
    ('c', 'D4*L3.1*D2'),
    ('c', 'D4*S4.2*I1'),
    ('c', 'D5*L4.1'),
    ('c', 'D5*M4.2'),
    ('c', 'D5*S4.1'),
    ('c', 'F4.1*S3.1*L2.1'),
    ('c', 'F5.1*D2*D2'),
    ('c', 'F5.1*D2*I2'),
    ('c', 'F5.1*P2*P2'),
    ('c', 'F5.1*P2*S2.2'),
    ('c', 'F5.1*S4.2'),
    ('c', 'F6.1*L3.1'),
    ('c', 'F7.2*P2'),
    ('c', 'F7.3*P2'),
    ('c', 'L4.1*D3*L2.1'),
    ('c', 'L4.1*F3.1*L2.1'),
    ('c', 'L6.1*F3.1'),
    ('c', 'L6.1*L3.1'),
    ('c', 'L7.1*D2'),
    ('c', 'L7.1*P2'),
    ('c', 'L8.1*I1'),
    ('c', 'L8.3*I1'),
    ('c', 'L9.1'),
    ('c', 'L9.3'),
    ('c', 'L9.4'),
    ('c', 'M6.3*D3'),
    ('c', 'M6.3*F3.1'),
    ('c', 'S4.1*F3.1*L2.1'),
    ('c', 'S4.1*L3.1*L2.1'),
    ('c', 'S4.2*D3*L2.1'),
    ('c', 'S5.1*D4'),
    ('c', 'S5.1*L4.1'),
    ('c', 'S5.1*M4.2'),
    ('c', 'S5.1*S4.1'),
    ('c', 'S5.2*D4'),
    ('c', 'S5.2*S4.1'),
    ('c', 'S5.3*D4'),
    ('c', 'S5.3*M4.2'),
    ('c', 'S6.1*F3.1'),
    ('c', 'S6.4*D2*I1'),
    ('c', 'S6.4*D3'),
    ('c', 'S6.4*P2*I1'),
    ('c', 'S6.4*P3'),
    ('c', 'S7.1*L2.1'),
    ('c', 'S7.2*L2.1'),
    ('c', 'S7.4*D2'),
    ('c', 'S7.5*L2.1'),
    ('c', 'S7.5*P2'),
    ('c', 'S8.4*I1'),
    ('c', 'S8.5*I1'),
    ('c', 'S8.6*I1'),
    ('c', 'S9.1'),
    ('c', 'S9.2'),
    ('c', 'S9.5'),
    ('c', 'S9.6'),
    ('c', 'S9.7'),
    ('i', 9),
    ('i', 14),
    ('i', 59),
    ('i', 62),
    ('r', 26, ('12', '12')),
    ('r', 26, ('12', '12|3')),
    ('r', 26, ('12|3', '12|3')),
    ('r', 58, ('1123|133',)),
    ('r', 58, ('1222',)),
    ('r', 58, ('1222|133',)),
    ('r', 82, ('2', '1113|33')),
    ('r', 82, ('2', '1212|33')),
    ('r', 82, ('2', '132')),
    ('r', 82, ('2', '222')),
    ('r', 83, ('2', '2', '2', '2')),
    ('r', 166, ('12', '12', '12')),
    ('r', 166, ('12', '12|3', '12|3')),
    ('r', 166, ('12', '12|3', 'T')),
    ('r', 197, ('11232|1233',)),
    ('r', 197, ('12123|1233',)),
    ('r', 197, ('12123|1323',)),
    ('r', 197, ('12222',)),
    ('r', 200, ('11223|1233',)),
    ('r', 200, ('12123|1233',)),
    ('r', 200, ('12123|1332',)),
    ('r', 200, ('12132|1233',)),
    ('r', 200, ('12213',)),
    ('r', 200, ('12213|1323',)),
    ('r', 200, ('12222|1233',)),
    ('r', 200, ('12222|1332',)),
    ('x', '0', '12345678', 1, 0, 0, '*', '.'),
    ('x', '0', '12345678', 1, 0, 1, '*', '.'),
    ('x', '01', '234567', 1, 0, 1, 'MOPKJMKMOJMP', '.'),
    ('x', '01', '234567', 1, 0, 1, 'NLNLNLNLNLNL', '.'),
    ('x', '01', '234567', 2, 0, 1, 'MNKMNMKOMLOKMKPKNMOKLNKPMMMOKM', '.'),
    ('x', '01', '234567', 2, 0, 1, 'MNLPLMMOJNOLMMMMNMJNNLNMMJPJMM', '.'),
    ('x', '01', '234567', 2, 0, 1, 'MNMPMMKJOLJMMNMKNMKJLMJMMOPKNM', '.'),
    ('x', '01', '234567', 2, 0, 1, 'MOLPNMLJNKJLMOLLOMLJKNJLMNPLOM', '.'),
    ('x', '01', '234567', 2, 0, 1, 'NNLJLOJJJNPNNNLPLOJJLNPNNPPPLO', '.'),
    ('x', '01', '234567', 2, 0, 1, 'OKMMMOMOLNKMKMMMOJOKLMOMMNMKMN', '.'),
    ('x', '01', '234567', 2, 0, 1, 'OKPLPJOLOKNJOKPKOJOLOJNJOKNKOJ', '.'),
    ('x', '01', '234567', 2, 0, 1, 'OOKJLPLPNLJOKLPNKKMMNNMJMLPMNL', '.'),
    ('x', '01', '234567', 2, 0, 1, 'PKMLOMNNMNLMMNLLONMMLKMNJMNMLL', '.'),
    ('x', '01', '2345678', 1, 0, 0, '*', '.'),
    ('x', '01', '2345678', 1, 0, 1, '*', '.'),
    ('x', '01', '2345678', 1, 0, 1, 'MNNKKONNNJKMMM', '.'),
    ('x', '01', '2345678', 2, 0, 0, '*', '.'),
    ('x', '01', '2345678', 2, 0, 1, 'MMMMOMMPMMMMMMNOMMPMMMMMMNMMMJMKMNMMMMLMMO', '.'),
    ('x', '01', '2345678', 2, 0, 1, 'MMMNLJNOJNNMMMKLMNMMLJLMMMKLMLJLNMMLLONNML', '.'),
    ('x', '01', '2345678', 2, 0, 1, 'MMNLOLKMNMNNKNOMJLOONOLKMKMNJNNLJLLMLMKNOK', '.'),
    ('x', '01', '2345678', 2, 0, 1, 'MOMLLJMLKNMMJMNJMMNOLMOKMKOMLOMMLJNNOONNLL', '.'),
    ('x', '01', '2345678', 2, 0, 1, 'MPOMLPLKNOMLPMNNPNMNMLOMKNMLOMMMOOOMOLNMMK', '.'),
    ('x', '01', '2345678', 2, 0, 1, 'NLJLONNMMKLLOMNMKNNOONLLMNOLLNNMMNPOMMMMOM', '.'),
    ('x', '01', '2345678', 2, 0, 1, 'NLNLNLLNLNLNNLNLNLLNLNLNNLNLNLLNLNLNNLNLNL', '.'),
    ('x', '01', '2345678', 2, 0, 1, 'NNOMKMLMPNMMOMMONMLMNLMOKKLMOMNMJMMLMOMMON', '.'),
    ('x', '01', '2345678', 2, 0, 1, 'NOLMOMJONLNLMMLOMLLNLMNLLNMJLMMKLKKNJMNMNK', '.'),
    ('x', '01', '2345678', 2, 0, 1, 'NONNOMONNNNMNONMNLMMNMLPNNMLNNOMOLNMNMLOOL', '.'),
    ('x', '01', '2345678', 2, 0, 1, 'OLOPJLPJLOKNNKJPNKPNKNKJOPOLNPKJLJLONLJKOP', '.'),
    ('x', '012', '3456', 2, 0, 0, '*', '.'),
    ('x', '012', '34567', 3, 0, 1, 'MMMPMNLLLNNMMNLOLOMNLLMMMMNMLMJMLOLMMMJMNNLMKLOLMNLLLOPMMLNL', '.'),
    ('x', '012', '34567', 3, 0, 1, 'MOMOMMMMLNMMMNMOLNMMMMMNMMMMLMLMMMMLNMJMNNLMKLOLMNLMLOPMLLNM', '.'),
    ('x', '012', '34567', 3, 0, 1, 'NMNOMLLMMNMMMMKOKOMMKMMNLMMNLMJMMPLNMMJNNNKMJLOLLNMMLOPMMMMM', '.'),
    ('x', '012', '34567', 3, 0, 1, 'NOJNKLNLMLLNNNLNOMNNMLKNNMJPMNKNMLMMOLOMMMLMNNONLLNLMNLNMOMO', '.'),
    ('x', '012', '34567', 3, 0, 1, 'NOKPLKMLMLKNONLNOMNONKLOOMKONMKNNLMNNLOMNNMMNNOOJLMKMNJOMNMO', '.'),
    ('x', '012', '34567', 3, 0, 1, 'NPKOKMOLNMMNMNLMMNNLKMOLMLKOLOJLLLNKOLPNKLKLLNMLKMOMNLKNLOLM', '.'),
    ('x', '012', '34567', 3, 0, 1, 'OJNNMMLMMNMNMLOLNMMMMMMMMMLMMMLOLMLOMNOMKNNMLNMMPKOMNLKMNMML', '.'),
    ('x', '012', '34567', 3, 0, 1, 'OJNOMMLLLNMMMLOMNMMNMMMMMMLMMMKPLMKOMMNMKNNMLMNLPKOLOKLMMMMK', '.'),
    ('x', '012', '34567', 3, 0, 1, 'OJNOMNLLMOMMNLNMNMMMMNMLNLMMNMKOLMLNLMNLMMMNLMMMPKNMNLLMMMML', '.'),
    ('x', '012', '345678', 1, 0, 0, '*', '.'),
    ('x', '012', '345678', 1, 0, 1, 'MPNPOKJMMMLJMMJMPM', '.'),
    ('x', '012', '345678', 1, 0, 1, 'NMJNPMMMJNPLMMJMPM', '.'),
    ('x', '012', '345678', 1, 1, 1, '*', '.'),
    ('x', '012', '345678', 1, 1, 1, 'MNPMKNKMMJMNLPOONJ', '.'),
    ('x', '012', '345678', 1, 1, 1, 'NMLMNNNNMNNMMNNNML', '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'MNMLNLMOLOMNMLNLNNMKONONONLMJMLMLMNNOLMMLMLLNLMKLKNPLMMMKKKMLLLLOMMMMLNKLMOMMMNK'
            'MMKOLNLMKN'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'MOPLMMMNMMLMMMMMKLMJMMMMLJNMMOMLMMNMMKJNOPLMMLNMMMLMJMOMMMNLNNKKMLJLMLNMNPNMLKNO'
            'NPMLNOOLMN'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'MPOLMLMONMKLMMNMJLMKMMNLKKNMMPMKLNMNMJKMPOMMLMONMNMMKNPNLMMKPNKJLLKMLLMNNONNLJPO'
            'NOLLMOPJLN'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'MPPLMMMLLMNNMMMMJLMJMMLMNJNMMPMNNLOMLJKOPOKNMKLLMLKNKMPLNMONMNLJNMJMMNMMLPMLLJMN'
            'LPMMMNPMNN'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'MPPNMMNONMKLMLMMJNMJMLNMKJLMMPMKLNNMNKKNOOLLMLONMNLLKMONLMNKNLKKMKJNMKLMOPOMNKNO'
            'OPMKLOOLML'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'NMLLMLLMMMNKOMMMKNLNKLKNLKNNMKMNKMLMLLNNMMNNMMMNLMMKLMLKOLMLKMLKKMKJOMLNMLLMLOMM'
            'MMLLKLMKOL'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'NOPMNNJLLMNNMPLLKMNJMPLNNJMLNONNMMPNLKLMONMNLJLMNMMNLNOMMLPNNNMLLNOLLMNNMKLNLLNM'
            'MKLNNMNLLN'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'ONOMNMJMLMMNMPMLLMOKMPLMMKMKNNMMMMLLMKKLOONMNNMMMMNMKLOMMMLMOMJMLMNMMMMMMLMNMMOP'
            'MLMMMPMKLM'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'PJJMNMJMNLMLNPMLPMPPNPNMMPMJNJLMLMPMLPPPJJJNMJMMLNJNPMJNMNPMPMJJNMJLNMNLMPMLMJPP'
            'MPNMNPPJNM'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'PKPNNOOOMLKMNKKLONPJNKMOKJLJNKNNMONNOKPKOJOKLLLONMOKPNOMKLNNMMKNKNNMNLMLNLLOMNMO'
            'NLNNMOLMKM'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'PMLLMKJLMMNMMPOMMLPNMPMKNNNJMMLKMKJLMLKKNOOMNPOKLMOMKLNMONJKOMKNNKNMLNMNLLOLMNOO'
            'LLLKMOLKNM'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'PNLLOOKMNPMMNMOPLLLMNJLMMLLONKONLKLLKNLNMMPLMONOKKKLNNNNNLPLNMOMKOKNLNMMPLOMMOMM'
            'KLNLMONNOM'
        ), '.'),
    ('x', '012', '345678', 2, 0, 1, (
            'POOMMNJOOMKKMPLMKMPKMPONKKMJMOMPPPLMPKLLONNJMNJPMJNJLMOJJMLPPMJNONOMNOMLKKLKMNPP'
            'KKNNMPLJOM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 0, (
            'MMNMMLMMMMMPMMMMMLOMMMMLMMJMMNMMMKNMMMMMMMNMNMKMMMMMMJMMMMLMLMMOMMMLMMMMMMNMPMMM'
            'MMMMMJMMMKMNLMMMMNMMMMPMMMMMMNMMOMMLLMMM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 0, (
            'MOMKNNMMPNMMJNMKLMMLLNMMMMMKNLOMMMNNLKLPOMLNNNMMLPKLMMKMNMMLMLLMMMNNKNJMKMMOMNMP'
            'KPLLKMMMNMMNMLMNMLONMPMNMJKNOMKMMLLMNMNM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 0, (
            'MOMMOMMMMMMMMJJMMJMONMMPMMMMNPMMOMJMMKKMMMPNJMMOKMKMMMMMMMPNJOMMMMOMMJMJMMMOMMMM'
            'KMMKMMMMMMOJPNMMMPMNMMMMJMMJOMMMMOMJMMOM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 0, (
            'MONMPLKMMKMMJNOJNOMLNOMLOMMMLKOMKMNLPKJMOMKLNLMKJMKPMMMOOMLNOLNMMKPLJNJOMMNOMKMM'
            'KMPJMMOMLMKNLNMOMKOLMMMKOJJNONMMMLNOLKPM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 0, (
            'MPNKPNKMOMMMKMMKMMMMMOMLOMMMMLOMMMMLNKKMOMLMMLMMKMKNMMMOOMLMMMMMMKPNKMKMKMNPMMMO'
            'KMNKMMOMLMMMLMMOMLOMMOMMMKKMPNKMMMMMNKPM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 0, (
            'NJLNLNLMLMLMNNNNONMLLKLKMLMOMLLNMMOKMPNLLNLMOKMMNLPMLMOMKLKLNLOMMLLNNNNNNNLJMMLL'
            'PLMNOMMLKMMOKLLKNLLMLLMMNNNNJLNNMLONNLLM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 0, (
            'NJMKPMOLLKLLNOKLJMLKOKNMNNNOKMOLONMPLPJNOLMKMPNOJNPLNNONKNMOMKJLLOPMLONKKNMJLKLL'
            'PNLJONNNPNOMMONKLMOKLLLKKNLOJMKNLKJMMOPL'
        ), '.'),
    ('x', '012', '345678', 3, 0, 0, (
            'NJPJPJPLJJLNPPJJJJMJPJNJPNLPJPPLPMPPJPJPPLPJPPMPJPPJNLPPJNJPJJJMLPPJJPPJJNPJNJLJ'
            'PPJJPLPNPMPPJPNJLPPJLJNJJPJPJPJNMJJJJPPL'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MMMMNLLLNLMMMJKMLMMPLLNNLLMNLLMNOMNMNMMNMLLLLMMOMLMNLMNLLNNLMJNMLLLNMJMOMMMMMNMN'
            'MLLMNMNNMMOLLNNLNNMLMNMNOMMPMMMMMPLMNNNL'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MMNLNMNNNMMMLMMMLMJMMLMNMMMKMMNLMNMMLLMLNLLMLLKMMNNNNMNMOLLMLMLPMLNMOMLMKMLMMMLN'
            'NKNMNMMNMOMNMMNLMMMMMKMMMOOMNMLMMMMNMMML'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MMNNMNNMMMMMLMNOMNMOJNLMMNMMJMLNJMLMNMMLNLMJNMMJMNMNNMMMNLMJNKMMMNMLKMLLLMNMMMMM'
            'MNLMMMMLMMJNMPLNNMNJMMMMLLOMMNNMMOMNLLMM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MMNNOMNPMLKMNLJOONMNOMPNOKMMOLLLPMMLONOLNNLOMNMPKNNOKMMOMPNONLKMPNKMKLNPLMNMMNOM'
            'NNKOMMKONMPMLKPMLNNOOMMNPNONMNNMMNONMLOP'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MMNOMLKMJOMMJMMJMNNMMKMLPMMKMNKMMNNMPMMPOMNMLMNMMJMPMMKPKMLMNMMNMKMNPMJMKMNMMKMJ'
            'MJJMKMJMMNMLNMMKMLOMMJMKMJJMMNOMNMMNNOMM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MMONNNNMKLMMNNMNKLMMLNMMKLMLMKMMNLKMMKJNLMOMKMMLMMNKMMMNLNMNMMMMNLONOMLMNLKKMLMO'
            'NMKPNMLLMMMMMMLMMMMNMMMMMMONPMNLMMONMNNM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MNLLNLLMNLMJLMMNLNPMMNMLNMPLMLLMMJLNLLNNNMLMNLJMLLLLMPLNNMLMNMNPMLLNLMLMNMLNJNMN'
            'LLNNLPLMLJMNNMMNMNNMMNJNMLNMNLLMPMLNNNNM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MNLMOMNPLLMMLMMMOLMLNMPLLJMLNMMJNMNLLNNMMPMNLNMNLMNLJMLLMPLNLNKMPNKMMMLMMMLNMNML'
            'NMNNLMNPNMNLNLPMJMMNMLMNMLMMNLMMMLOLMLOP'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MNONONMJLLPMMKLNMLMPJMPKLJMLKLNMLMLLMMKNLMLKNNMLOLMMJMLLMPKJLJMMJMKLLKMNLMONMNJL'
            'MLMKLMNPNMLNOPPMMNLKJLMNNMNONONMMPMLLMOJ'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MNPONPOMLOMONLNLLJMNNKMPLMKONPOMLMPNNLNLKMPNJLMLLNLNMKOLKMPNJLNMMOLJNLNLKMPNOKML'
            'LNLNOKNMLMLJJLMKMJKNMLOKLNLNNPOMMNLJJKNM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MOKKOKKMPKMMJNLPKONLLOMKPMMKLKKMNLKOJKOPOMKLOKLNKJKJMMKPOMKLONONMKKOJNJNOMKOMOMP'
            'KJPOKMJMKLNOONMOMOOLMPMONJPLOKKMNLKOOOOM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MOLLOLLMNLMNLJPNKNMPPNMLNMLLPLLMJMLOLKONNMLPNKMJKLKLMLLNNMLPNJOMMLKNLJLJNMLONNMN'
            'KLNOLLLMKMJNNJMNMNNPMNNNJLNPOLLMMPKNNNOM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MONLKLNMMLMJMKOMOMMMKMNLMNJNMNNMMMMKMMMMNMMONKMKOMOMMPLMLMNMLOMMLMMMMMMMLMLKPLNM'
            'KNLOMMNMMMOLMKMNLNMKMLMMONLKMMMLMOKNLNOM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'MPMNKNLNLMOMONNOMKMLMNKJMOMMMPNJLMKLNJJOLPPMONMLPKJNOMMMNKJMKNMMNLOLKNOLLMMPMMKL'
            'JKLJMMMKNMLOPMKNJJLMKLMMLOOLPMNMMLMKLNKN'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NKLLKLLNLLNJNLNLONMNNNLLLLPLNLLNLMLKNOKLNLLNNOMLONONLPLLNLLNNLKMNLONNLNLNLLKJNLL'
            'ONLKLPNNOMLNNLLNNNNNLLJNLNLNKLLNMNONNNKN'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NKLMLMNNKMNNKMMKLNMMMLMMLMJNMLNNMMNLLNNLMNNMMKMMLKNONNMONNNMLMNMMLNNLMNMNNMNJNMN'
            'KNNKLONNNMMNNMLMMMNMNNOLMNNMNNNMMMOMLMOL'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NLJMMJMMNLNMLMMMLLMLNMNOMMMMNMNLMMPNNNMLLNMNJLMMMNNNMMMMMNONLNNMMMMPMMLMMLJLMNLN'
            'NNLMMMMMLMMJKLNMLMLNLNMNMLMMLJMNMLLLPMMM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NLMPNMJLJPLMJKKJNMLKOJLMPLMJKMJLKLMNPLLPPNMKMLLKNJLPLMJPJLMOMOLLLJLMPKJOJLMLMJNJ'
            'LJJLJMJNLLKMMKLJLMPKNJMJOJJOLMPNLKNMMPNL'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NLONNNLLMMNMLNNLMPMMMMLOLNMNMJMNLMNLLNNMMLJMLNMLLMNLNMNLMLOMPMMMLLLLNNLLLLOLMMLM'
            'NMNNNMNLNMLLKMLMNPMMLMMMLLLLLONNMMMPLNNL'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NMKMNMLMMMMMNLMMLNNMNNLKLMMNMNMMLNONNLLNNMKNONOLLMOMLMMNLMMMMMMLNMOMMNMMMMNKMMNN'
            'MNMNKMMMMJNLLNNLMLKLMMMLMLMMNMMMMMNLMLML'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NMLOPLNMMLLMMLKMPLMMNMNMMNMNONKNPMMKMNOMOLNOMOMPKMNMNMNMMNMNLMJMMNJNMLMOKLLMMNNM'
            'NMMONMMLOMPMMLNMNLOONMMNOMMNMLONMMPLNLPM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NMMNMMLLLNLMLMMLMMJMMLLMNLMLMMLLMJMMNMMNNNMMMMJMMLMNLMLNLLMMMMMJLLMMNMLMLLMMMLNL'
            'MLLMLMLNMJMMMMLLLMNMNLMLMLLMMMNNJMMMMNML'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NMNMMNJNLPLMLMNOMNMMLPNLNMMPLLMMLMMNNNLKMMLLMLMLNONNMMPNPNLLNMMMNJMLKMLLMLNMMJNL'
            'NOLLPMLMLMLMNNNPMNMLNLMJLLOMMNMNMMMNLPMN'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NNMONMONKONMOPJKLMLJJKLMKLMOJMONPNMNOLNKKLMJMLNPLOLOLMOKKLMJMPNLNOLMOPOPKLMNMKLK'
            'LOKNOMONLNPMMPLKNMKJLKMKPOKJNMONLJLMMKNN'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NOMLOMLNNLNOLNLNKMPLLNLMNLKLLMLNNJMOLKONNLMLMKJNKLKLLKLNNLMLMNOPNLKMLNLNNLMOONLN'
            'KLNOLKLNKJNMMNLNNMNLLNONNLNLOMLNPLKMMNON'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NPMNJLLMNMKMMNNMMKMLMNPLMKMMMNNOLMKNNKKNLKNMOLMLOLKNKMMMNPLMKNMMMLPNMNMLLLMPMMON'
            'KLLKMMMOLMLONMPNOLLMONMMLMMLPMNNMLMKNNJM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'NPNMLMMMMMNMMKLMMLMOMMMLMNMMKNMLOMLKMJKMMNNKNOMOOMJMNMMMMMLMLKMMMMNMMKMNMLNPMMLM'
            'JMMKMMMLOMONNMMMLLMKLMMMNMMOPNMNMOMLMMLM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'OLLNMKJNKJNMOJMMLLMPKKNNMNMMJKOKNMONLNMNKOKJKLMNMLNLNMMMKNNKLJNMNJMOMJOMLKLLMPLK'
            'NLNMMMMLLMNKLONKKOKJLKMPMOMPLLNOMPLLOPMN'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'OLMNLMNOLNOJNNLLNMKLLLKMLKPNLMNONOMLNNLLLKMLMNONNNNNKPNLLKMLMNLKONNMNNNNLKMLJLKL'
            'NNLLNPNONONMMNKLOMLLKLJLNNLLLMNOKLNMMLLO'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'OLNJNLPKOJKNOMMONNMMMPKLKKNPMNPKMMNNKLLKJONMLLMMNOLKKNPKPKLMNMLMKPLNKMOMPKNLNPOO'
            'LOOLPNOOLMMLNMKPKLJMOONPMOOMLNJOMMNNNJNK'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'OLNOLNOONOOOLJPNNLNPPKKNNKKOPNOOJLNLLNLNKKNPLNLJNLNLKKONKKNPLJLNOONLLJLJKKNLOKKN'
            'NLNLOKLONLJLLJKKOLKPKNOKJLNPLNOONPNLLKLO'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'OMKLMKLOMLOPMMMMMONMMNKKMKJLMKLOMLKMMMMMNKKMOMLMMMMMKJLMNKKMOMMNOLMOMMMMNKKMPNKM'
            'MMMMLJMOMLMOOMKNOONMKMPNMMMMMKLONMMOONMO'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'OMLMMMMOLLMMLMLNMOOMMNKMLMMMLMNKLJKLLNLNMKMNMMNNLNLMKMLMMOLLLMMNKLMMNMMLNMLLMMKM'
            'MMLMNMLKLNMLKLMLMMMMONMLMNMNNOMKJMMLMLMM'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'OMMMMMMKMMKMMMMMMMJMMMKMMKMMMMMKMJMMMMMMMOMMMMJMMMMMKMMMMKMMMMMJKMMMMMMMMKMMMMOM'
            'MMMMMMMOMJMMMMKMKMMMOMMMMMMMMMMOJMMMMMMK'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'OOMMOMMOMMOMMKOMKMPOOMKMMKMMOMMOKJMOMKOMMKMOMKJKKMKMKMMMMKMOMKOPOMKMMKMKMKMOMMKM'
            'KMMOMMMOKJKMMKKMOMMOKMMMKMMOOMMOPOKMMMOO'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'OOMNOMNOMNOPMLNMKMMNNLKMMKJNNMNOLMMOMKOMLKMNMKMLKMKMKJNMLKMNMLOMONKMMLMLLKMOPLKM'
            'KMMONJMOKMLMMLKLOMLNKMPLLMMNOMNOMNKMMLOO'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'PKLMNLKOOKNMLOMLJMMKOLNNNOMMOMOJMMNONPLKKPMOLKMMNOPNOMMNLNNOMOPMOKLNNOLMMJLKMOLO'
            'POLLMMLKKMMLLKNLJMKOLOMOMLLKKLMPMKJMNONO'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'PKNMKNMPLMPONMMLOLOMMMJNLJKMMNMPMKNKNOKLMJNMLOKMONONJKMLMJNMLMKOPMOLNMNMMJNKOMJL'
            'ONLKMKNPOKMLLMJMPLMMJLOMMNLMKNMPOMOLLMKP'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'PMLMMLMPLMPLNKOLMNJOOMJLLJNMOLMPKPLMNMMLMJLONMPKMNMNJNMLMJLONKMJPMMNNKNKMJLMLMJL'
            'MNLMMNNPMPKNNKJMPNMOJLLMKNLOMLMPJOMNNMMP'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'PMMLMMNJMLJNMNNMMMLNLNJMMJNNNMNJNLMMMMMMLPMNMMLNMMMMJNNMNJMLMLMLJNMMMNMLNJMMNNPM'
            'MMMMNNMPMLNMMNJNJMLNPMNNLMMLMMLPLNMMMLMJ'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'PNKMNJMOLMNMLKMOMLMOKMNOKOMMKLMJMMPLNMLNMPLKJNMMNLMNOMMKMNOKLKMMOMLPKKLMMJKNMMLL'
            'MLLLMMOKNMMJKONMJNMKLLMMMLOONKMPMOMLPMNO'
        ), '.'),
    ('x', '012', '345678', 3, 0, 1, (
            'PNNNMLMKMMPMNNNNMMMLNNNNMOMLMLNLMMMLNKLNLNLMMNMMNLKNOMLMNNNNMNMMKMMNLNNLLJNNMMJM'
            'KLLLLMMKNMMMLLNNLNLMJMMMLNNLNNNPMLMMNMMK'
        ), '.'),
    ('x', '012', '3457', 2, 0, 0, '*', '.'),
    ('x', '0123', '4567', 2, 0, 0, '*', '.'),
    ('x', '0123', '4567', 4, 0, 0, 'MMMNLMMMLMMNNMMLMMMLNMMM', '.'),
    ('x', '0123', '4567', 4, 0, 0, 'MMNMPMMMMMMMPMMMMNMJJLLM', '.'),
    ('x', '0123', '4567', 4, 0, 0, 'MPOOOOPPOPPOOPOOMOPOOOOM', '.'),
    ('x', '0123', '45678', 1, 0, 0, '*', '.'),
    ('x', '0123', '45678', 1, 1, 1, 'NPNLMPNLNMNLNPMLNPNM', '.'),
    ('x', '0123', '45678', 1, 1, 1, 'OOMLKOPMNONMKLNNLJJJ', '.'),
    ('x', '0123', '45678', 2, 0, 1, (
            'MMNLMLKMKNMOLMMNMNLKNMPLOJMLMLOMNMNMMMLLKPMNLMJNNMONMLNNLLLLNJMLOMPLLMLLMNKLNNNN'
            'KMJNLPMNMNLMLMKMMMNNMOLOMNMNMLMLNOMMLKMN'
        ), '.'),
    ('x', '0123', '45678', 2, 0, 1, (
            'MMOMNNMMLLLKNNOMMLMMNPMLOMOLKLKNLPLOLKMNNPMNKLNLMKMLOLMMLKLMMPLNMMNMMOONKLLONMLN'
            'OMKLKKLNKMOOMKKMKMNLNKLOKNNMMOMMNMLMMMMN'
        ), '.'),
    ('x', '0123', '45678', 2, 0, 1, (
            'MOLPMNNKNLMPNOMKOJOJNMNPLLMKMKLOOMNJOJPKONMONMLKLMKPMNLJPJOKLLMOKMNKNMNPMLOJPJOK'
            'NMLOLNMJMOLPKMNKPKOJMLNPMLKKKNMPLLMKOJOJ'
        ), '.'),
    ('x', '0123', '45678', 2, 0, 1, (
            'MPMKNKMLOLMKNPNMMLMONPLJMJNLLKMLNNMMNMMMNOKMMKOLNLMKNNMNNKLMPPLMNLPLMJPNNMMPPMLM'
            'NNKMMJPMNKNNNMLNLLLKNMMONKPMPLMKNONMMKLK'
        ), '.'),
    ('x', '0123', '45678', 2, 0, 1, (
            'NLMMMMNMMNKMLMLNMNNNMJMMLNLMMMMMNJNLMMNMLLLNMMNMNNMLKMLNMMMNNLMMMMNMMKMMOLNLMLMM'
            'LMLMMMPMNLMMMNLNLLMNJMNNMLLMMLPMMMNMMMML'
        ), '.'),
    ('x', '0123', '45678', 2, 0, 1, (
            'NMMOMPONKLJLJLMNMPMLMKNNOOMMMMKMLLNPKLLNMNOMMNMMMKLNNLMMMLNLLKMLMLJNNNKLMMMLJLMM'
            'NLLMNLOMONMOMOMMMKNMJNLMKMNMLMONMLLMNMNM'
        ), '.'),
    ('x', '0123', '45678', 2, 0, 1, (
            'PMNJOKOMKLJLONMNMKMMOOLKOKONMLLKNOMOLLLNNNMKOLONMKLKONNOLLLNNLMNNMMKLLNNNNLLMKNL'
            'OLNNOMLKLLMNNNLLMLNLMMMMNLMLMLMMMMNMMLMM'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'MMMOMMOLOLMMNNNNNMMKMMPOMKMLNMMMNMNMLLMLLONNLMKMNMNNMLMNJJMLJMMNLLNNNMOMMMMLMKML'
            'KMLMLMMLMNLLLLKNJNMJMMLMLKNLMLMNKNMMNPMJ'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'MMMPMOMNMMMLKMMMNPMLNMNLNLMMMMNMMMNNMNLMLNMLLMLNNMNMMLNOKLLNNLMLNMNNMMLKMMLMMOLN'
            'LMLMLNMMMMLLMMLMLMMMMMMNMKMMMMMJNMMLMNLJ'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'MMOMMLLNLNMNMNMMKLMMLMMLNMMNMLOMNMMMLNNMMKMLOMNMKNLMMMKONONNNNMMLMMMMMLOLOMNNNMO'
            'OMOMMKMKMLNNNMPLOLLMMJNKMOLNLOMLOJMLLMOO'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'MNLLMKOMOLMNLNMMMNMLLMLKKNMNMNMLLMMKLNLMMNMMNMOLLMMJMNLLLKLMMKMLMMLMLMLMMNMJKLML'
            'KMLNMNMKMNMKLMMLOLMLMNLOMMLLLLMNMMMMNKML'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'MNMMMLMMMMMJLNMNLMLONMMLNMMNMLOMNMNOMPLNMMMMMMMMMLMMMMMNMLMMMLMMMMMLMMMNNMMLMMML'
            'OMLNNNMKMLNPNMOLPLNKMMLPMLNLNLMNLLMLNJNL'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'MNNMMMMMMNLJLNMOMNLPNMLNNNMNMMNNMMNONOONMMNLMNLMMMMONMMMLMMMMMLMMLNLMLMMMMMMPLLM'
            'OMMNMMMLMLMPNMOMPMNLNMNPMLNKNNMMLMMMNJMK'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'MNPOOOONKJNJKLLLNOLJJNOPOOKLLLKLLMPONKJNLKNNOKKNPMLOLPOPPONNKKKLNNKLPLKJMPNKKJLL'
            'KKONPONJMLJKLLONOLLPNOPJLONLLJMOKKONLJNO'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'NLMLNMMMMMLOMNLMMMMNLMKKLOMMMNLLLMLLMLKMMKMMMMONMMMJMMMMMPLMNOMLMMKMMMLLMMMPJNMN'
            'MMOLNKMOMLNMNMMNMNLPNMMKNMNMLMLMMMLMMLMN'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'NMLKNKMKNMMNMMMMKLMNLMKNKOMNMMKNMMLKNLOLNLMMNMOLLMLMMNLLMLMMMMMMLMLMMMMOMMNKNKMK'
            'NMNNNLMJMNNOLMNLPLMKMMMMMNLMMMLPLMLNMKON'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'NMMNNOLLMNMNMMLMMLMNLMKLLPMMMNMMLMLMMMKMLLMMLMONMMNKMMONMOLMMOMLMMJMNMMMMLMOKMMN'
            'OMOMNKMNMLONNMOMNMNNMMNLNLLMMMLNNKLMMKNM'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'NMNONPPMJLKLJMLMMOMLLKPNPPLMLMJMMLNOMKLMMJNMPLJMNLMOONPNNOMMJJLMMNJMNOJLLNMKKLMM'
            'JLPMNPKLLMLKMLPMOMMNKPNLLPMMMLNOJJNMMLMO'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'NNNNLOPMJLLKKLKKMNKKLLPOOPNMKLKKLLNNOLKMLKOOPNKMNLLNNNPOONMOJKNMNOKKNNJKLNNLLKKM'
            'KNPMNPLKLLLLLKOONKMOLPNKKONKLLNNKJLMKKMN'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'NOONPPPLJKJKJKMMLNMKKJPOPPJNMKJMKLONMLKLKJMMPJJLOLKNPOPOONLMJJJNOMJMOPJKLOOLLKMN'
            'JJPLOPJKLKKLKMPMNMNOJPOKMPOMKKNNJJPLMKLN'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'PMMLNLNMLMJMNMMMMLMMMOMLNMNMNMLMMNMNMLNMMMNMLMMMMOMMLMLMMMMMNMMMMNMMMLNMOMMMMMMM'
            'LNMMMMONNMMLMNNMNMMLJNMMMLMMMMPLNLNMMMML'
        ), '.'),
    ('x', '0123', '45678', 2, 1, 1, (
            'PNNMMNNMLLJLLLKLMMLLLJNNNNMMKLLLLJNMNMLMLLONNMLMNJLMPNNNNMMNLLMMNOLLNPLLJNNMMLLM'
            'LMNMNNJLJLLMLKNNMLMNJNNLKNNLLLPMLLMMLLMM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'MMNMLKLKOMKMNLMNMLLMNMKNMMLMMLLLLKKLLLMMNMLMJLNLMMLNKNLKKMNKMNMMLLNLMNLLMMOMNLMM'
            'MNLLNLMMNKLMMNNMMMMMNMLMNNMNOKLMLMLMNMNNLNLLLMNMNMNNMNLLMNMMOLMNMLLMMLMLKMLLNMMN'
            'MNMMMLLLMMMLNNMOMMMKMNOMMLMNNMLMMONLMONLMNOONNLMMONMNLOMNNMNLNMMLNNMNLKPNOMNLMNM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'MNLNLOMMLMNNKMLKJLKLLLLLLKMLLMLMPNNLMLLLNKMMNKKNNMMLMKNMKMKPMLNMMMKLMMLLMNMPMMML'
            'MONNKMLMLKNLMMMNMLNNMONOMKNKNLNOMPKLMKNLNLLMMLNONJMMONNNLLPMNOMONNLMNOOONLMNMNLM'
            'MOLMMMOLJMMLNOKNNNNNNMONMNNMLNNMMNLMNNMLLMLJLMMLLOJMKOOKNOMKMLMOMNLLMNOMLKMMLMMM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'MNLNNLONMMNNLKMMLNNNNMMMNLMMMMMNNMLNNMMPMNMMMNLMNNMNMMMNMLMLNMLPMNMMMNMMKLMNMMNL'
            'MNMNNNNONMNMNMLLMLNNNLMMMNMMMMMMNNLNMLMNMMMNMNNLMLNMLMNNNNLKMMMMMMMMPNMNMMLNNNLM'
            'NLNOMNMNNMMMMNLMLNNMLNMMNMLKMNMNNNLMMMMLNMMNNOMMNNNNNLLMMNLMMMPMNNMMNNMMNLNMLMMM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'MNMPMMMLOKJOMMMOKNMLLLMMNNONLMMKOLLMKLNMMLLMLNMOMLMNOLKNKNLNLMMMMNLNLMMKMMMONLLK'
            'KNMNMNNMMKOMKMLLKNLJLNMNNLOONMMOLPMLKNNMMMMLMLNPNKMMNONMMLNLMLMMMMLMLLNKNMMNNNKM'
            'MMNMNKLMMLKNNMLNMMKMLMNKMMLNMLMNLNNLMMMJMLKMKMNMLPMLMMOLMOMNLMNMLNNLLOLLMNMOMLNM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'MNNLLLMNKPMKNMMMNKMNMNKLMLLMLLNNLNLNMNMMMNNLOLLMMMNMJLNMPMKNMNMMMMNMNLNOMLNNLLMN'
            'OKLMMLMMMLLLMPLLNMNONNMLJMLJMNMJMLONLMNKMMMMMNLLMNOMLMNLMOMMLNLLMMNMMMNLMNLMLLNM'
            'MLLMONOONONMLNNNLNPMMMLNMMNMNMNLMLLMLNMNKNOLOMJNMLMOLMMKMNOMLLMLNMKMMKONMLLLMNJL'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'MONNMLMOMNKMLMMMMMLMMMMNMNNNMMPJNLLNLMMMLMMJMLMMMLLONMLNLLLOOMNMLMNMMOMNMLMLMMMN'
            'NMLLLMMMOMJPNLLOMMMNMLJMMNLLMNMNMKMLMLLNMLMOMKMLMOLNNMNMOMMMNLLMPNLMMLMLMLLOJMLJ'
            'LMNMNNLMNNMMMMLMNMMMMMLMOMNMLNNMMOOLMNMLLMMKJMLJNNLMMMLNPLLMMLMNOLLMNMMMMLMMNMNM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'NLLKOMMOJMNMMMMMMMNMNMKLLMLMKMMMLMNMNNMMKNNMNMNMLMMLLMMMPMOMLMNLNLNNLNNMLNNKLMON'
            'OMMNLLLMLOLMMMNMONMOLMNLLMMKMOMLMLMNMLMMMLMNMNMLLNMMLLMNNMLOKOLLMMNNNLLOMMLLMLNM'
            'PMLMMMMMMLNNMMNKLMNLMKJOMMMLMMNLNKLOLNLNMMOLNMKMNMLNNMLNMKMLMMMLOMLMNLOLMMLMNNMM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'NMNMNNMNJNMMLMNNNMLMONKLLMPNLNMKMPLLMMLMLNMLKMMLMOLLLMNNMKPNNMNMMMMMLMMLMNNMMNNM'
            'LKNLMNKMNKNMLKNLMNKMNLMMMLMMNMLLJLNLLLMLNMNMLNMNNNLLLMOLMMLMMONLNLKMMLLMMMNNNNNM'
            'LLLMOMJOMJLPNMLOMMMLLMKNLMMMLMNOKLMNMOLLMNPMMMONNNMMNMNKLMMMMLMMMNLLNNOLONLNKMNL'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'NNONMNMMMMKKNMNNNLMLMLKLKOMLLMLKKMKMMLMLLMKLJLMNMLKMKNOKJNOLNNOLMMMKLMNKMMOMMLKO'
            'ONLMMMMMNLJMLOMMNMLNNOLLKLNKLKKMJLLLNJOMMNLLLNMMPMNOKOMMLOLMOONLMMKNNNLMMLLMPOPN'
            'MNLMMNKLNLNONMLNKNMKLMPNLLKMOMNPNNNNLNNLMLOOOMKNLOMOMMOMNMMOLKNNMNLNOMMPNLMNKMLK'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'OLKPMMLPMMNMMNMMMKLMMMJMMMJMMLOPNLMKLMMKMKMOLKKLMKMKLMLNJKMMLOKKMKMMLKMLNMMLMMMM'
            'JMMKLMMLPMPONMKMMMKPMMOMLNLJMMJMMNKKLMLKMMLPONMMJMKLMMKMLMMNMJMMOMLMKKMLMLKKPMMO'
            'LKPLMNMMNJLLMKMMKKMMMMJMLMMNMKMMMPMMOLMMKLJNPLMOPNLMMKMMOLKMMLKMKKLMNMMLKMKLKMJM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'ONLOKLNOMMMLLMMKLKNKLMJMKLJMKJOOMLLKNKMMMKMOLKLJLKMKLMJMJLMLNOLMMKMKJKMLMLMNKMKL'
            'JLMKNKLNOMOOMMLLKLKOKLOMLMJJMMJMLMLKJLLKKMJOOMKLJLKLLKKKNLLMMJMMOMLMMKKNMJLKOKLO'
            'NLONMMMLMJJLMKLMLKLMLKJKNMLMMKMLKOLMOLKLKJJMONMOOMNKLLLMONLMKJMMKKLMMLMLKLKJLMJM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 0, (
            'OOMPNLPPMMMNLMNMLLONNMLNNLLMMLOPMLLLOMMOMLMOLLMLNLNLLMLMLMMLOOMOMLMMLLMLMLNOMMNL'
            'LNNLONNPPMPOMMMLMLLPNLOMLMLLMNLMNMMLLLLLMMLPOMNLLLLLLMLNONLMNLNMOMLMOLMOMLMLPNLO'
            'OMPPMMMNMLLLMLLMMLNNLNLMOMLMNLNNNPLMOLMLLLLMPPMOPMONNMLMOOMMMLOMLLLMMNMLLLLLMMLN'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'MMMMOJMNLMLKMMLLOLLMLKONLMMNNLMLKMLLLNKMNNNNKLMLMMLMMLLMMLKMNMNNLMKLMMNLMLLNLNML'
            'NNMMNLNMLNMMKONLMKMMLOMKLLMLLLKNNNNMLMMMLMLNNMOOLJLKLNMMLMMMNNMPLMLNMNMMLLMLNLOM'
            'LNLMNLNMLOMMKMMLMLOKLMOLMJOMLLLMLLKMLNMLNLNNMMLMNMNOLMJMNLMMNNMMLLOKLLOLMLMMMNLK'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'MMMNMNMLLLLMMMKNLKONMMKKLNMKLOLMLOMLKMNMPLLNJPKMNLLOLLOKKOMLMMMMPLKLOKLLMMOKMNLN'
            'MLLLONMMLLMLNMONNLKNMNNLPKOOMKKNMLKPMMONMPMLMNNMOLNNNLLMMMLMOKNNLKKLMJNOMKKOMLMN'
            'KONMLOMNLMKJLNLNMOMKLMOLMNNMNNOMNLNPMNMMNMONMMMNNOKLLOMNLOKLNKMKKJKMNMNPOLNKMLMO'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'MMNMMMKMNLJNONNOOPMMNNNLMOLMOLMMJMMJMOLOMLMMMLLNLJLNMLNPLLNMMMLOMLMOLLLMNOLMOLMO'
            'LNLJMMNKMNMMPNLMOOPMMMMMMPNNLLNNNJLLLMMPOMNMMPMOLMPMOOJMMLONNLNNMMMMONOMNLNNMMMM'
            'MNMKLJLLJNNMNNMLNJLNOMNOMNONNPNLMMMMMMOOPLLPMKLMMJMMNNMNMMNMOLOMLNMLPLLMJMNNLNNL'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'MMNMMMMLOMLNMLMMMNMLNNLLMONMLMMMMNMMMMLKLLLMNMKNMLLLMLNMMLOMMMMNNNMNLLNMNMLMNNLK'
            'LNNMLOLMNKMMOKNMLOKMMLNNNMLMMNMNLOONNMLNNLOMLPLJMMOLPLOOLMMMOMLNNMMMMLNNMMLLMMLM'
            'NONMNPKNMLLNLOLNMMLLLKMNNLKMNNKMNMNNNMLPKOMKNMPMMJLNMKNMMMNMMLNMMNMMKOLNMMKMNMNM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'MMNMNLMLMNMMNMONKLLLMNLNMNKLLKNNNLKLMMMMKMPLMLMKNNNLLNMMMMNLMMKOLKKLLLMMNLLMLLLL'
            'LKMOLKKKMMMNKMKMLKLMLMMMMLNNLMMLKNLKMLMLMPNNLNOLMMNMNNMMMMOMMLNMLMLKLKMNLLLMLMKN'
            'MMMNKMMLLKKMMLLNLLLLOMLNMMLLLMNLNNLMMLMNOLLNMNNMLLNNOLLNLNKLNNKPMLMNNLLMLMKLNLLN'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'MNMLMNMNNMNMNMNMNNLLMNOMNLMOMLNMMLNLMMNMJMNLNLMKMONMMLNONMLMNMMMJMOMLMLMMNLMMNNL'
            'MMNOLLMMNNMNMLMMMNNLMNLNLONLLMOMMNMLONLNMJKNMLLNKMKMLMLMNMNMMNLNNONNMNMLNLMMMNLL'
            'MMLMMKNMMMNNLMLLMLMNNMLMNNLMLNMMLNMJMMMNKOKLMMNLLKMNMMLMNLMNMLMOMNNLMMLLLLMNMLML'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'MNNLOMPLKNMMKPNMMLONNMLMNNNNLMMMLMLLPOMNMNOMKOKMOMNMLOMKLMMMLMOLMLMNMNLNKOOKKNML'
            'KOLLLLKKNOMMKMLMNLNMKMMKKOMKMLNMMLNLMNLLKMMNMLMOKMMKLONKLMNKMNNOMLMLLOMKMMNMMLLM'
            'KKNJLKMKNNMOMMMKLLNLMOOLMKNNLNLMMLMMMNOKLMNMMNMMMOOMKNNMMNLOLMNMLLLMOKOONMLMKNLK'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'MNNMMMLMLMMLKMMLPKKNNLLMLMMMMMMLKMLMNMMMMMNNMNNMMMKMMMMLLLMMNMNMMLMNMLLMLLNNNLML'
            'MMNLNMMONMNMLMNNNKNNMLLMMMMMLNMMMMMLMNMNLNMMNKMPLMKMKMMLNMNMNMMMMMMMMMMMMMNMMMMM'
            'KMLLLKNLMLMMLMLMLMNLKNLLKLPMLLMLLLLMMMMMMMMOMMMMMMNMLNMLNNLMMMMMMMMLLLMMMMMMLMNL'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'MNNMNMMMLNLLNMMLLMMMNMMNLMLLMKLMNKMMMNMMMLNNLNLKMMMMJNMMNOOLNMLMMLLMKMNJMNMMNMLM'
            'LMMMMMNMMLMLLOONLLMMNMNNNMMLMNMLLLLNOMKMNMKMMNMNMLMPMMMNNNLMLNMLLLONMLLMMMKMMLMN'
            'MNMMNMKMNNOLMNMNNMLMLNLMNLMMMMLNMMNMMPNNMOMNMMKNMMMLMNMLLMKNLMMLMLOMLLNNMMNOLMNM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'MOLOLLMLLJKMKMMMLMLNNLLMMONMMMPLNNLMMMLMNNLJLMMNNMMOMMMLLMKMOMNMNNMMMKMMMKMMMLMO'
            'NLMMLNNMLLLPLKMMMLMOLLJLNLMNNMLPMKMMLLNMMNNLMONKNMMMOMMLOMLMMLMMPMLLMMMLLMMOLMNJ'
            'MMOMJNONNLMLNLNNLMLMLLNMOMOMMMMMNLMNMMMKMLNOLMOJONMMLMNPPLMLMMMMKMLNLLNNMNLMNNLM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'MOMMMNOMMNMMNOLNLMNNKMMMNLLNNMMLOLMNNKNNNMMMOMMMLMLKNMMNOKLNMMNMMLNKMMNKNMMMMNNN'
            'LLNLNLLNMMMMLNMLOKLLNLMMMLMMLKKLOKKNMMKMNMMMMKNLLLLLLNMMMOOMKLNMMLKNMNKLLMMNMLMM'
            'NLMMLLNMKKMLNLMMNLLNNLNMKMNJMNMMLMNLMMNMMMMMNJLMNNKLMLMNMKLLMMLLLMLLNLLNMNMMNNML'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NLMMMNMOKLNKKMKLOOMNNLPMNLMMOMMMLMMNNMMMNNMMLMNMKNKMMNMLMLNMNMMMLLNLMNLNMPLLLNML'
            'KMPKLMKMLONNLKNLOKKMNLMMLNMMMKLMOMLMMMMMONMNMNNKLMLMOMKNMMLLKJNLMMNONKMOMMMMNMNN'
            'MLONNNKNMMMLLMMLNLKNMLJLLNLNLLNNLKMLLMLNMNPMKLNLKLLLLNMMLLMLMNLLLNLLMONLNMNMMNKM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NLMOLMMLMLONLMMOMLLMMMMLNMNOLNLLJNMLPLNMNMJNMMMNMMNNNMMLLNLNLNMMNMOLNLMNMLMPLNNM'
            'NMNMLMMMLMLLPLNLOMLOLMNJMLMNMLMNNOMMLMNNLNNLNKMLMNMLMLLLLLMMNLLMLOLJMMOLMMLNLNMN'
            'PMOMLNNMJLLMLMMMMNMMMLNLLMMMLNNLMLLNNLLLMLMKLMNNONPNMMMNLLLJOMMOLMLMPMMMNMMLMLLM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NLMOOOKONLKMPLMMPLLOMJMMOPMMMLNOKLKNLMPPMPMNLPMNMNMJNPNOMMNOLNMPMPMMLPPNLPMLMPOP'
            'MMMNLOMKONONONMKMPLOOONMNONMPMMNMKMPLKLLMMNONOOPMOLLPMNOLMPLMMMJNMNMPJMLJLMJOOON'
            'LMOKLKLMKMNLJJKLMNMMPOMMLJPLMLMMOOKMNLMPLLMOOKLNOKLOMMONNLMMMLPMPJNPOMLNNKJNMJMM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NLNMLNMMLOLMOMLNMNMNLNMLNNKNNNMOLLNNLMOLOLOLNMLMOMOLOLMOLLLKLMLMNLMMNMNNMNMMMOOO'
            'LKOLMMMMLLONLNMNNLNMLPLNKNMNJLLKNLLNLPKLMLLNMLMLLNLNKMLNNNNMLNONLMKLMNLMJMMMKKPN'
            'MLMMKNNKLLNKOLPLLNMMMNLLNLLMONLMLMKKLOMKMMMLKMLNMONLOLNOMMLKLMNLLMLNLLLNNNLNNOKL'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NMLLMNKMMMNMPNMLMLMMLMNLNLNMLMMMMMLNKLNMNNMMMNLMMOMMMMMOMLLNKMMMMMNMMMNMMOLMMNNO'
            'LLNMOLMMMNMMKMNLMJNMMMMMMNMLLMNLNLKMMMMLMMMMMLNKNLMMLMLMONPMMLNMMLMMMMMKLMNMMLMM'
            'MKMMLNMLKLMMNMMNMNMLLMMNMMMLMNLMMNNLLMNJOMNMMOLMNNOLMLLMMMLMNMMMMNMLMLMMLNNMMNNM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NMMLMMOMOONOOLLMJOLMKONLLMMLMNMMOOMOMLMLLMMKNMNNNMLMNKNOOMMMMLMONMNMLMPLNKLMNNNM'
            'MMNLNMOJMKMMOMMMMPKNMLOMNKLOOMLNLKLMNMKOMNLMLNMLMLMNMMKNMNPNLKLKLNONOMMNKNMMMNMO'
            'MNNJKNMLJMNKLMMOMOKNJLKMMPMKNKNLMMLLNLMNMLMLMPMKLLMLLLMLMLMLMLKKMMKKJOKKKLMLMNMN'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NMMMONJMMMMLMMMLMMMOLLMMOMMMLLNMMMLMMLNPMMMNMMMNNMMMMNNMMMMNMNMPMMMLLMNMMMMMLNOM'
            'MLMMMOLJMMMNMMMLLMMMONNMMMNMNMMMLMMMLLMMLMNMNMOMMNMMMLMOMNMMMMMLNMMMPMLMLLMMMONN'
            'MMMJMMMNMMNMLMLMMMNMMOMLMLMMMMMNOMLMNMLMMLMMMJMNMMMOLMNMNMMMLLPMMMMNMNMMMLMNMLMM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NMMNMLJNNLMMMNMKMMMMMLNMMMLLKNNNMLNMMKNNLMLNLMMLMMMMNNLMLMNLMNMNLMLKNMNNNMMMKNMM'
            'LMMMMMMJNNNNMNMNKMMNMLNLNMLNNMNNMMMMNNLMKLLNNMMMLLMLMKMMMMMNMLMLNLNLNMKMLNMMNMLN'
            'MMNJLMLMMNLLLMNLMMMMMMNKMLMNMMMMMNNLNLKMMNLMNJLNNMMMMMLNNMMLKNNLMMNNMMLNMNMLMLNM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NMMNMMMMMNKOMLMOLNLMLNMMNOMOMMMMOLMNMMNMMMMMMNMNNMNMMNLMLNMOLMNMNMMNNNLNMONMLNMK'
            'LOLNNMLMMNNMMLMNLMMLMOMLMPNMNLMMLPMMMNNNLLMMMLMMNLMNLMLLMNMNMNNNMLLLMNLNMLNMMLLM'
            'MMLLLMMLLMMMMMMLMMMMNNMLNLNLMLLMMNMMMNNKNNLOLMLMMPLMKMOMNMMNMMMMMMNMNKNMNNLNMNML'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NMMNNNJNOKLLNNNLNKMNLMMLNNMNLMNNLMLOMLMNNMNNMMMMNOLMMMMNMMONMNMNNMNLMMMMNNLMLMNN'
            'MLLOMNLJNONNNOMLLNKNNNNNMNMMMLMOLLMMMLMKLNMNNNNNMNKMNLONMNNNNMNMNNMNNMLMMMMMNNNN'
            'MMNJKLKNLMMMMMLKMONNNNMLMMNNNKNNNNLNNMLNKMMNNJKNNLMNLMNONMMNLMNNMMMMNNKMOLMMMMML'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NNMNMMMKJMKMMMLNJLMNMMLLLPMMMMLNONMMLLOMNMLLKOLMMLMOMKMMMNOMNNMMNMMMMKKMMMNLLOLP'
            'MMMLMNMMKJNLKONMNJLNMMLLOMMMMLLMMKLOMMNMLNMKNONMNMNMPMMMNMJMNMMOLMLLMKNMMMLONLML'
            'LNNMMMKMOMMKKMMPMNMLJMMMNOPMMMNMNKMNNMLMNMNONMKLNMLLMNMMLMLLNMMMKKLMKMPONMMMMKMN'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NNMPMMLPLNONKMLMKMNMNKNNMKLLMNNPOLMMNMOOLNLNLNMLLMNLNOLKLMLMNNMOLNLMNNONMKNNMOMK'
            'LNNMNMNLPLPNKLMMMKMPMMNLNKLNONNLNOMNNMLMMLLPNKMKLMMLKMMMNLKMLLLKNLNLOLMNKNMLPMMN'
            'NMPLNONLONLLKLMNMMLLKMNMNKKMLMLLMPMLNLMKMNLKPLNNPONMNMMLNNMLMNOLNLNOKLNNMMLLMKNN'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'NONOMLLMMKOMKLMMPLKNNMLMKLMMMLMMKMMLMNLMLNMMMMNNLLLOLNLMLMMLNMLMLNMMMKNLLKMNNLKM'
            'MMLLKMNLMLMMONMMMPLONLMMLLLNLNLOMNNNLMLMLNLMMNMOLNLLMMMMLMKNMNLNMMMMMNMOMLMLMOMM'
            'LNKNOLMNOMMMLNLMLLNMJMLMKNMNLMNLLMMNLLLOLNLNMMMMKLLOLNMKMOMMMLMLONLMJNLMLLNMNLMM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'OMMOMNLOLMPLMMLMMMMMMMOMMLLNNLNOOMLNNMMNMLMNMLMNMNMMNMMKLLMNMKNMLLLLLNMMMNLMMMMM'
            'KMNLLMLMMNMOLLMMNLMLNLLOKOLLMMKNOLLNNMLMMLNMOLMMKMLLLNMLLOOMMNNMKOKLMNLMMNNMLNML'
            'MLMMMMLLKKLLMLMNMLLLMMNLMMOMMNLLNKNOKOMLMNOPLMMNLMLLLMMLLMLLLLMLLLMMNLLNMNMLLMLL'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'OMOPLMLPKOMLJONKJJMLLNMLLJMLKNOPMLMPMKLMLNLOLNKLNPLLNLLMMKKMMOKMLNLKNNLNOJLMKLLJ'
            'MLLPMLLLPKPOMKKMKJJPLMOLNMLMLLMKLMKNNMLJKLLPOMLJMMJLJKPLMNJONMNNOLNLMLKMNNOLPLMO'
            'MOPLOMONMMLLNLMOOPNNJLMKMNJONJNNLPMLOLKJJNMMPLOOPMMLLOMKOMOLKNMLNLNLMNONPMLLKNML'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'ONLMPMNMNLMOOKMOOLNPOJMMPOMNOKOMMLMNNOPLNONOLONOKNMKNPOMMNNMNONLNONOKOPNKOMNOPPO'
            'MOMNNPONMNMOMNNMOOLMPMONNMOMPMMNOMNOKMLLONOMOMPOMMLLOONPNKOKMMMJONNNLKONJKLKMPMO'
            'NLMNLMLKMMOLJKMLLNKMOPMONJOKMLMKPMMNOLOOLKMMMNLOMMNPOLMNONLNOKLNOKNPMKLNNMKONJMM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'ONMOMMKOMMMMMOMMMMNMMLNMMMLMMNOOMLMMNMNPMMMOLMMLMMMMNNLMLMMMNOMPMMMMNMNNOMMNMNMM'
            'LMMMNMMKOMOOMMMMMMMOMMOMNMLNNMNMMMMMNMLMMMLOOMMMLMMLMMMMNMMOMLMLOMNMPMMNLNMMOMMO'
            'NMOKMMMMMNLLLMMMMMMMMMNMNLMOMMMMMOMMOLMMMNLMOKMOOMNMMMMMONMMMNPMMMNNMMMNMMMLMLNM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'PMLPOMOPOKMNOMNOOKMONMNLOOLOOMPPMNMOMOMMOMOPNMNMLOLMLMMMLNOMMPNMOMOOMMMLMOLMOMOO'
            'LNLOMONOPOPPMONMOOKPOMPOLMMNMLNONMNMMMNKOOMPPMOOLMKNOOOOMLOMNLNMPOLOMMOMMMLMPOMP'
            'MLPOKMKLMNMNMMMKLOLNOONOMMOMNKNLOPMOPNOOKMLMPOKPPMMONLMOPMLOOMMOMMLMMLKLOMMMNMNL'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'PMMMMLMKJMMNOMMMKMLMLNLMLMLLMMKNOMNMOMLMNLMLLNNMMMMMLONNMLONMPMMNLLMMMOLMOMOMLLM'
            'LMMMLMLMKJNKKOLLMKMMMLLMNNNMLMLMNMNNMNMMMNMKPMMONNMNMMMMMLKMMMMKKLMMMLMLNLNMNLLL'
            'OLMMMLKMONMLNNNPMMNMKMMMMKMMMMMLMKLNPNMOMMNMNMKLMLOLMLLMKLNMMLMLMLMLKNPNMNNMMNNM'
        ), '.'),
    ('x', '0123', '45678', 3, 0, 1, (
            'PMOMNNMLNNPLOMONMLKKNNNONKMOLLKMKKNLOMNMKLNLOLOMMMNKMMLNNMMNMPKMKLOLLOMMMOKOMNNK'
            'MMNMKKNMLNMKOMMLNMLMNNLNKNLLLONLLPOLMNKNMKMLPJKOLNMMKLLNMNMMKNLMKOONMNNKNNMKMNLL'
            'OKMMNLMMKMNOLNLLONLOMNLLMMKMLNKNKLLKPMMOMMLJMMMLMLONMKLLKKMNNNMOONOLOLLKNLNNKLMK'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MMMMMMMPLLMMLMMLNKOLLMOJMJMNLPPKLONLLMKLJMMMMMMOOPNMMNMLNOMNMMMLNMLMNNLMNLJNOKNM'
            'MMJNMNMLNLNOLMOMMMMLLKKNNMKPLMNKMKNMLNLM'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MMMMMMNMMPMMMNMMMMMMMMKMMMMMMMMMMMMMMMMONMMMJMMMMLMMMJMMMMMMMMNMMLMMMNMMMMMMMMMM'
            'LMMOLMMLMMMLNMMLMJMMMMPMMLMMMMMMMMNMMNMM'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MMMNLMNLNNMMNMMLMLLMNMKNMLMMMMNNMNMLONLOONMLLLLMNKKLLJMMLNMNMLMNLNNMMMMMMMLNMLLM'
            'LMMMMMMNLMLOLMNMNMNNLMPLMMNMNMNLMKLMMMMM'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MMMNMNMMLKMMMMMNLMMMMLLLMMMMNNMMMMMMMLMNLNLMMMLLNOMMMNMMONJMMMMMMNLNMMMMMMKMMNMM'
            'MNMMMLMMNMMOLMMPMOLLMMLLLMMMMMMMMKMMNMMM'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MMMPPMKPLMPNNLKPNNNNPMMNMNJOONNNMNPNMPLMMNNNMPNOLMMNPMKNNNLPMMKPPMMNNPNPMPNNNNLP'
            'KNPMKNMMMNPMMPPLNMNPNOMPNMNNPLMPPMMPNNPN'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MMNLMLMMONNMNMMOMMNLLNOMLNMLOMOMMOMMLNLKNLOKLMKMMMNKMNMLJNMNMNMKNLLNMMNLMMMKNLLM'
            'MNMNMMMMLLOLMMLMOKNMNLLLMNMLLMMOLNNMNKML'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MMNNLNMNMKMMNLMMMMMMMMPLLNMMMMMMMNNMNMMJNLLMOLMMLMLNLPMMMMMLMMMMNMLMMNMMMMLMNMNL'
            'MMMJMMMMLMMLMMLNMPMNNMJNMLMMLMNMLMMMMLMM'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MMNONLMLMNMLLNMLMLKMNMJNLLMMMLMNMMMNNNMPKNMLLKLMLNLMLNMLMNMNMNMMMNLNLMMLMNNOMLNM'
            'MMLOMNMNLNMLLMNLNKNLLMMLNMLMMMNNLOKNLLMM'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MMOLLMLLMMMMMMKMNLMMMMMMOMMMMMMNLLOMLKMMMOOLMLLMMMLOKMKNMLMMMLPNNLLNLMNKLOMMNLMM'
            'LMLMPLMNNLNMNOLMLMLLOMMMMMMMNMNLOMLKLNMN'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MNMLNLLMMMMMMMNLLLLMLLLMMNMMMLKMNMMNNMPMLNMLLNNMJNLLMNLNMNMNMLMNLNLMMNKNLMOLMNMM'
            'NMMMMLMNMNMLMMLNLNMLMMMMMNNMMLMNMNNLMOLM'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MNMMMLLNMMMLLMMLLNMLLLLNMNMMMLKONLMNNLNOOMNONMNMLJLLNJMMMLMNMLMNMNMLMMMNLMPKKNMM'
            'NOLNMLMMMOLNMNKNLKKMMMOMMNMMMMLOLMMLLNMO'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MNMMMNMMMPMMLNMMLLMNMLNNMLMLKLNMMLMMMMMLKOKNJMNNMLMOLNMMLLOMMMNKKNMNKMMNMMNMMNMM'
            'MLLOLOMLLOONNMMLMKNMKOLNMLMNOKMNMNLNKMMN'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MNMOONNMOMONOMNMNKKNMNMMMMMPPMOKMMOKMOOMMMMKMOMPOMMMOMNNOKMMMNNMMNNNNOKOMOOKKMOO'
            'NNMMNNMNNNMMNOMMMMKOMPMMNNKMMMNMOMNONKON'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'MOMLNKMONPOLPJPKLKLMKPMPMPMNLJKPPLLMMMNMMMNNPMKNLMMMMMJNJOPOMKMMMOLNNLPMJNOMJNLK'
            'MNKJMNMKOLLLKOOKOJLNLLMOMJNJNOOKKNNMLJNL'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'NJNNNJLMMMMNMMKMLMLNMJMMNMMMMMMOOLLLJNMMMNNMMNLMMMJNNMKLMMMMMNPMMNNLMMONOLMLOLMM'
            'LNMMPMMOOMMMOLMMLMMNNMMMNJLMMMOMLMNNMOML'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'NLNLLLLKMMMOMMKNLMLONLNKNKMMMKMNNMMLKNMNLNNMMLMMMLKNNNKLMMMNLLPNNLLLLMNNNMMLNMMM'
            'LOKMPLMOOLNLOMKMMMMLNMNNOLLKNMOKMLLNLNML'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'NMLKKMPLMNMLMNPLLMMLLMNMLMKPPMMMLMKMLKMNNMMMNKMPMNLMKNPLMMNLNMPLLMMLLMMKLKMMMMMM'
            'PLLNPLNMMLLNMKLNMNMKMPNLLMMMLNMLKNMKLMML'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'NMOKKMLLMMMMMMOLLNLMLMMMOMMMMMMMKMNLMNMMLMMNMKMMMLMMNMOLMNMLOMLOOMMLNMMNKNMLMMMM'
            'LMLMLNJMMNOLMNLMMMNKMMMLMMLMOMMLNLMNNMML'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'OMMKKMPLMNJNOKPLNLLNLMNNMNOOONOLMNKLMKMNNNNLNKNOMNMNKNPNOLKLOMPLLMMNNJLKMKOLLNMJ'
            'PNLNPNOMMNLNMKLKNNLKNONLNMLNLKMLKNMKNLJN'
        ), '.'),
    ('x', '0123', '45678', 4, 0, 0, (
            'OMMMMMNMMMMNMMNMMMMNMMMMMMMMMMMMMNLMMNMMMLLMMMNMMMMLNMNMMMMMNKKMMKKMMMMNMLMMMNMM'
            'NNMMKMJOOMMMOLMMNMMMLMMMNMMMMMOMLMKNMMMM'
        ), '.'),
    ('x', '0123', '4568', 2, 0, 0, '*', '.'),
    ('x', '0123', '4568', 4, 0, 0, 'MMMMMMNPMMNMMMLJMLNMMLMM', '.'),
    ('x', '0123', '4568', 4, 0, 0, 'OKOLOOOMOKOPPKOMOOOOPOOO', '.'),
    ('x', '0123', '4568', 4, 0, 0, 'OLPNOPONOLOOOLONOOOOOOPO', '.'),
    ('x', '0123', '4568', 4, 0, 0, 'OMOMOOONOMOPPMONOOOOPOOO', '.'),
)

PG_BASES = (
    ('signed', (0,), '3/4', (
        93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112,
        113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131,
        132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149,
        150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167,
        168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185,
        186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 202, 203, 204, 205,
        206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223,
        224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241,
        242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259,
        260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277,
        278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 294, 295, 296,
        297,
    ), (
        '16086328294389921911362737109575153901524958254754452663422549010825702038811199'
        '57844427314881548026047434862521336736657001016571310452568329011828094474300385'
        '97918220218981981450396043051979553446860440352396321355345450917328827014946569'
        '64741850621361297553972795938802924393670349769894257374486721676817014928992920'
        '26525127382012679455972704826655726079408061274154975677080868025012320290922181'
        '22031777680893'
    )),
    ('absolute', (3, 4, 5), '3/10', (
        67, 68, 75, 76, 73, 74, 77, 78, 79, 84, 89, 86, 91, 92, 30, 31, 58, 59, 61, 27, 57, 25,
        51, 52, 54, 45, 47, 46, 11, 17, 15, 38, 39, 41, 43, 6, 7, 21, 35, 34, 36, 2, 0, 64, 65,
    ), (
        '29218619891781985039540175459706579000'
    )),
    ('absolute', (6, 7, 8), '8/25', (
        67, 68, 69, 70, 72, 80, 81, 82, 83, 85, 87, 88, 90, 30, 31, 58, 62, 28, 55, 26, 25, 19,
        50, 51, 52, 24, 23, 33, 18, 47, 46, 9, 11, 14, 13, 40, 41, 8, 7, 4, 22, 1,
    ), (
        '31395194390186081218787105634048000'
    )),
    ('absolute', (9,), '9/80', (
        77, 78, 58, 60, 55, 56, 20, 50, 53, 32, 49, 47, 46, 9, 10, 17, 16, 37, 39, 41, 44, 21, 12,
        36, 3, 63, 64, 65, 66, 106, 109, 121, 131, 200, 201, 205, 293,
    ), (
        '1041610963695062359862572107750'
    )),
    ('absolute', (10,), '1/11', (
        71, 77, 29, 58, 62, 55, 20, 50, 52, 53, 32, 47, 48, 46, 9, 10, 17, 16, 39, 41, 42, 5, 21,
        12, 36, 3, 63, 64, 65, 66, 106, 121, 131, 200, 201, 205, 293,
    ), (
        '146704821501569390568168609600'
    )),
)


if __name__ == "__main__":
    verify_group('pg', 'all', PG_ROWS, PG_BASES)
