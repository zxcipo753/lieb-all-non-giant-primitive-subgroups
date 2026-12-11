# The first certificate records a rational basis. The two group certificates
# record nonnegative multipliers as finite decimals, interpreted exactly.
MATCH_BASIS = ["S10.6","M4.2*S3.2*S3.2","S6.6*S4.2","S6.2*S4.2","L10.5","S6.3*S4.2","S4.1*S3.1*F3.1","S10.8","L5.1*L5.1","S7.2*S3.1","TARGET","S4.2*S4.1*S2.1","S6.2*M4.2","S5.1*S5.1","S10.1","L9.4*I1","M6.3*L4.2","S8.6*S2.1","M6.3*S4.1","S4.2*S3.1*F3.1","S7.4*S3.1","S8.3*S2.1","S6.4*M4.2","S6.6*S4.1","S6.1*M4.2","S10.2","S6.3*M4.2","S5.2*S3.1*S2.1","S7.7*S3.1","S7.6*S3.2","S5.1*L5.1","M4.2*S3.1*S3.1","S5.3*S3.1*S2.1","L8.2*S2.2","S6.6*M4.2","S8.1*S2.1","M6.3*S4.2","S10.7","S5.1*S3.1*S2.1","S6.6*F4.2","S8.2*S2.1"]

WITNESSES = {
    1440: {
      "cuts": [
        ["S8.7*S2.1","0.0135616205826151"],
        ["S5.2*S5.2","11.6921114050955"],
        ["S7.2*S3.1","2.88417410273152"],
        ["S7.7*S3.2","0.0404733635444821"],
        ["L7.1*S3.1","0.101250210209449"],
        ["S7.4*S3.1","0.0819428821249461"],
        ["S4.2*D4*S2.1","8.13790968238278"],
        ["S10.1","45.5316491385906"],
        ["S10.2","17.4947863000482"],
        ["S5.4*S3.2*S2.1","3.68510634894367"],
        ["S10.8","0.000118874418858108"],
        ["L9.4*I1","0.0164184861541793"],
        ["S6.4*M4.2","2.36399169442701"],
        ["S4.4*S3.1*F3.1","37.6755932761300"],
        ["S8.1*S2.1","311.409288411487"],
        ["L10.4","0.352792719708304"],
        ["S5.1*S3.1*S2.1","514.588015689318"],
        ["S5.4*D5","0.0575847548083800"],
        ["S6.6*S4.2","0.182028077915996"],
        ["S6.4*S4.4","0.0851291649212364"],
        ["S4.4*S3.2*S3.2","5.56116569795853"],
        ["S7.7*S3.1","0.238525719606787"],
        ["S6.2*S4.2","7.22256596134412"],
        ["S6.1*M4.2","179.267070949623"],
        ["S6.2*M4.2","5.67835658318528"],
        ["S5.1*L5.1","30.5137954293722"],
        ["S5.4*L5.1","0.0341558678185309"],
        ["M6.3*S4.4","63.5491986929851"],
        ["S5.4*S3.1*S2.1","8.20462019860349"],
        ["S9.8*I1","0.000779198843548134"],
        ["S8.2*S2.1","62.9814864824823"],
        ["L10.5","0.646508983474772"],
        ["L6.1*S4.1","0.112350327367651"],
        ["S10.5","0.00369554047100212"],
        ["L7.1*S3.3","0.152563388252100"],
        ["S4.4*L4.2*S2.1","1.17905760321419"],
        ["S8.4*S2.1","0.0830554370178242"],
        ["L8.1*S2.1","0.172109356982822"]
      ],
      "local": [
        ["1032547698",25,6,"3.99419054883284"],
        ["1032694875",17,14,"6.04784686338833"],
        ["1054327698",9,22,"6.82844393884435"],
        ["1054327698",11,20,"9.67903426841447"],
        ["1054327698",7,24,"15.3050984652816"],
        ["1054327698",7,16,"51.9163880333027"],
        ["1032684957",15,16,"124.278482480229"],
        ["1054327698",5,26,"25.9661960288978"],
        ["1032965874",7,8,"9.04899266521161"],
        ["1032674598",15,16,"11.4071266255039"],
        ["1032547698",15,16,"55.1003116191446"],
        ["1032965874",15,16,"46.8035495374298"],
        ["1032547698",8,23,"14.3094685260119"],
        ["1032547698",10,21,"25.6874053280656"],
        ["1032674598",3,28,"13.5864965234437"],
        ["1032694875",23,8,"132.874686898706"],
        ["1032684957",5,26,"8.35140583143526"]
      ],
      "routes": [
        ["1207864539","3:001|6:000101","0.642287851779822"],
        ["1295468730","4:0001|4:0101","0.707036694480735"],
        ["9574318260","2:1|2:1|2:1|2:1|2:1","1.12653177083870"],
        ["4891673250","10:0010010101","0.797049206769711"],
        ["9847615230","2:0|8:00100101","0.132076686007019"],
        ["1207864539","3:001|6:001001","0.484243919058878"],
        ["4891673250","10:0001010101","0.329482564068981"],
        ["9847615230","2:1|8:01010101","0.598225026810621"],
        ["0485617239","8:00010101","0.503187999062053"],
        ["9847615230","2:1|8:00100101","0.396230058021055"],
        ["0485617239","8:00100101","0.577359759939313"],
        ["0485617239","8:01010101","0.0459840118373362"],
        ["3698517420","5:00101|5:00101","1.12653177083869"],
        ["0758314269","4:0001|4:0101","1.12653177083869"],
        ["9126543870","2:1|2:1|2:1|2:1","1.12653177083869"],
        ["0126783459","2:1|2:1|2:1","1.12653177083869"],
        ["1295468730","4:0101|4:0101","0.419495076357975"],
        ["1298735460","2:1|4:0101|4:0101","1.12653177083869"],
        ["1204537869","3:001|3:001|3:001","1.12653177083869"]
      ],
    },
    1512: {
      "cuts": [
        ["S4.4*S3.2*S2.1","9.41578016185820"],
        ["S9.5","0.187803573796473"],
        ["S5.3*S4.4","1.80675145535239"],
        ["S4.1*S3.1*S2.1","252.274021193664"],
        ["F6.3*S3.3","0.691381948084976"],
        ["S5.1*M4.2","449.758369293716"],
        ["S9.2","2.12807926879108"],
        ["S9.1","75.2764187788344"],
        ["S6.2*S3.1","13.7614548591368"],
        ["S7.1*S2.1","242.356458239640"],
        ["S7.7*S2.1","0.0736901949669114"],
        ["S6.4*S3.3","0.186403142061017"],
        ["S5.4*M4.2","3.87620662915050"],
        ["S6.1*S3.1","416.562211567146"],
        ["L9.3","0.350133924654234"],
        ["S5.4*S4.1","4.32665702340401"],
        ["L9.4","0.646453096237471"],
        ["S5.2*S4.4","3.77101737070560"],
        ["S5.4*S4.2","1.11570562703859"],
        ["S9.6","0.0829401864509901"],
        ["S4.4*S3.1*S2.1","66.8278736555169"],
        ["S9.4","0.314730463221930"],
        ["S5.1*S4.4","10.4979613014876"],
        ["S6.4*S3.1","0.650263321719653"],
        ["S9.7","0.0236806141413155"],
        ["S7.4*S2.1","0.288398108594428"],
        ["L9.2","0.00716970324222240"]
      ],
      "local": [
        
      ],
      "routes": [
        ["103254768","2:0|2:1|2:1|2:1","0.870660346641115"],
        ["105476328","2:1|6:001001","0.189552737585702"],
        ["583716240","9:000010101","0.497576087945653"],
        ["483167520","9:001001001","0.429466760641899"],
        ["105476328","2:0|6:010101","0.217665086660275"],
        ["024631758","7:0010101","1.00845095686810"],
        ["105476328","2:1|6:010101","0.137790610226984"],
        ["105476328","2:1|6:000101","0.463442522395125"],
        ["103254768","2:1|2:1|2:1|2:1","0.137790610226963"],
        ["014567238","3:001|3:001","1.00845095686809"],
        ["186527430","3:000|3:001|3:001","1.00845095686809"],
        ["483167520","9:000100101","0.578984196226182"],
        ["583716240","9:001010101","0.510874868922437"]
      ],
    },
}

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, isqrt, prod
from pathlib import Path
import ast


def need(condition, message):
    if not condition:
        raise ArithmeticError(message)


def partitions(n, largest=None):
    if n == 0:
        yield ()
        return
    for k in range(min(n, n if largest is None else largest), 0, -1):
        for tail in partitions(n-k, k):
            yield (k,) + tail


def shape(parts):
    return tuple(sorted((k for k in parts if k > 1), reverse=True))


@lru_cache(None)
def classes(n):
    out = {}
    for part in partitions(n):
        den = prod(k**a * factorial(a) for k, a in Counter(part).items())
        out[shape(part)] = factorial(n) // den
    return out


def accumulate(out, p, scale):
    for k, v in p.items():
        out[k] += scale*v


def times(p, q):
    out = Counter()
    for s, v in p.items():
        for t, w in q.items():
            out[shape(s+t)] += v*w
    return out


def det(n):
    return {k: (-1)**(sum(k)-len(k))*v for k, v in classes(n).items()}


def subtract(p, q):
    out = Counter(p)
    out.subtract(q)
    return out


def solve(matrix, rhs):
    n = len(matrix)
    need(all(len(row) == n for row in matrix) and len(rhs) == n, "square system")
    a = [[Q(x) for x in row] + [Q(y)] for row, y in zip(matrix, rhs)]
    for j in range(n):
        i = next((i for i in range(j, n) if a[i][j]), None)
        need(i is not None, "singular rational certificate")
        a[i], a[j] = a[j], a[i]
        pivot = a[j][j]
        a[j] = [x/pivot for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                v = a[i][j]
                a[i] = [x-v*y for x,y in zip(a[i], a[j])]
    return [row[-1] for row in a]


@lru_cache(None)
def atom(tag):
    if "*" in tag:
        z = {(): 1}
        for t in tag.split("*"):
            z = times(z, atom(t))
        return z
    name = tag[0]
    args = [int(s) for s in tag[1:].split(".")]
    n = args[0]
    if name == "I":
        return {(): 1}
    if name == "D":
        return det(n)
    k = args[1]
    if name == "M":
        need(1 <= 2*k <= n, "matching index")
        return {(2,)*k: 1}
    if name == "L":
        need(0 < k < n, "block index")
        return subtract(classes(n), times(classes(k), classes(n-k)))
    if name == "F":
        need(0 < k < n, "determinant split")
        return subtract(times(det(k), det(n-k)), det(n))
    need(name == "S" and 1 <= k <= n, "spectral atom")
    js = (0,) + tuple(range(2,n+1))
    a = [[Q(comb(r,j), comb(n,j))*Q(n,r)**j if j <= r else 0
          for j in js] for r in range(1,n+1)]
    rhs = [int(r == k) for r in range(1,n+1)]
    coeff = solve(a,rhs)
    need([sum(x*y for x,y in zip(row,coeff)) for row in a] == rhs, "node values")
    out = Counter()
    for j, c in zip(js, coeff):
        accumulate(out, det(j), c)
    return out


def degree(tag):
    return sum(int(t[1:].split(".")[0]) for t in tag.split("*"))


def matching_certificate():
    n = 10
    sizes = classes(n)
    shapes = [s for s in sizes if s]
    target = {(2,)*r: sizes[(2,)*r]*Q(2,5)**(r-2) for r in range(2,6)}
    need(all(t == "TARGET" or degree(t) == n for t in MATCH_BASIS), "atom orders")
    cols = [target if t == "TARGET" else atom(t) for t in MATCH_BASIS]
    rhs = subtract(subtract(sizes, {():1}), {(2,):Q(sizes[(2,)],3)})
    w = solve([[p.get(s,0) for p in cols] for s in shapes], [rhs[s] for s in shapes])
    need(min(w) >= 0, "negative coefficient")
    for s in sizes:
        need(sum(a*p.get(s,0) for a,p in zip(w,cols)) == rhs[s], "matching identity")
    beta = w[MATCH_BASIS.index("TARGET")]
    need(beta >= Q(17117,100000) > Q(1,6), "matching coefficient")
    return beta


def cycles(g):
    seen = set()
    cs = []
    for a in range(len(g)):
        if a in seen:
            continue
        t, b = [], a
        while b not in seen:
            t.append(b)
            seen.add(b)
            b = g[b]
        if len(t) > 1:
            cs.append(tuple(t))
    return cs


def inv(g):
    a = [0]*len(g)
    for i,j in enumerate(g):
        a[j] = i
    return tuple(a)


def conjugate(g,h):
    out = [0]*len(g)
    for i,j in enumerate(g):
        out[h[i]] = h[j]
    return tuple(out)


def projective(n):
    q = n-1
    p = 2 if q == 8 else 3
    def mul(a,b):
        if p == 2:
            v = 0
            while b:
                if b & 1:
                    v ^= a
                b >>= 1
                a <<= 1
                if a & 8:
                    a ^= 11
            return v
        a1,a0 = divmod(a,3)
        b1,b0 = divmod(b,3)
        return (a0*b0-a1*b1)%3 + 3*((a0*b1+a1*b0)%3)
    def power(a,j):
        v = 1
        for _ in range(j):
            v = mul(v,a)
        return v
    gen = 2 if q == 8 else 4
    need(len({power(gen,j) for j in range(q-1)}) == q-1, "field generator")
    tr = tuple((i^1 if p == 2 else 3*(i//3)+(i+1)%3) for i in range(q))+(q,)
    gs = [tr,tuple(mul(i,gen) for i in range(q))+(q,),
          (q,)+tuple(power(i,q-2) for i in range(1,q))+(0,),
          tuple(power(i,p) for i in range(q))+(q,)]
    eye = tuple(range(n))
    need(all(tuple(sorted(g)) == eye for g in gs), "field permutations")
    seen, group = {eye}, [eye]
    for h in group:
        for g in gs:
            u = tuple(g[j] for j in h)
            if u not in seen:
                seen.add(u)
                group.append(u)
    need(len(group) == (3 if n == 9 else 2)*q*(q*q-1), "semilinear order")
    return group


def as_perm(code,n):
    p = tuple(map(int,code))
    need(tuple(sorted(p)) == tuple(range(n)), "representative")
    return p


def root_hi(x,k):
    x = Q(x)
    need(x >= 0 and k > 0, "root domain")
    den = 1 << 48
    goal = x.numerator*den**k
    lo,hi = -1,den
    while hi**k*x.denominator < goal:
        hi *= 2
    while hi-lo > 1:
        m = (hi+lo)//2
        if m**k*x.denominator >= goal:
            hi = m
        else:
            lo = m
    ans = Q(hi,den)
    need(ans**k >= x, "upper root")
    return ans


def tile_options(l):
    # Each bound is K times the modulus of the cycle product to power v.
    t = [(1,Q(0))]
    if l == 3:
        t.append((6,Q(2,3)))
    if l == 4:
        t.append((12,Q(1)))
    for j in range(l//2+1):
        for a in range((l-2*j)//3+1):
            for b in range((l-2*j-3*a)//3+1):
                t.append((2**j*4**a*6**b, Q(j+2*a+4*b,l)))
    return t


def cap_root(ls,p):
    # Upper bound on B^(1/m), including all rounding before a negative power.
    m = sum(ls)
    v = [Q(1), root_hi(root_hi(p*p,m)-1,2)]
    if all(j == 3 for j in ls):
        v.append(root_hi((root_hi(p,len(ls))-1)/2,2))
    for s in map(Q, ("1/3","2/5","1/2","4/7","3/5","2/3","7/10","3/4","4/5","1")):
        K = prod(max(k for k,r in tile_options(l) if r <= s) for l in ls)
        v.append(root_hi((p/K)**s.denominator, s.numerator*m))
    return min(v)


def edge(a,b):
    return min(a,b),max(a,b)


def as_matching(edges):
    M = tuple(sorted(edges))
    need(len({i for pair in M for i in pair}) == 2*len(M), "intersecting matching")
    return M


def circular_label(bits):
    a = "".join(str(b) for b in bits)
    return min(w[i:]+w[:i] for w in (a,a[::-1]) for i in range(len(w)))


def routes(g, wanted):
    cs = cycles(g)
    groups = [[edge(c[i],c[(i+1)%len(c)]) for i in range(1 if len(c)==2 else len(c))]
              for c in cs]
    edges = [e for block in groups for e in block]
    out = defaultdict(list)
    for k in range(1,len(g)//2+1):
        for sub in combinations(edges,k):
            if len(set(i for e in sub for i in e)) != 2*k:
                continue
            selected = set(sub)
            tag = "|".join(sorted(str(len(c))+":"+circular_label([int(e in selected) for e in block])
                                  for c,block in zip(cs,groups)))
            if tag in wanted:
                out[tag].append(as_matching(sub))
    need(set(out) == wanted, "missing matching pattern")
    return out,edges


def group_certificate(G, limit):
    n,order = len(G[0]),len(G)
    data = WITNESSES[order]
    base = subtract(classes(n),{():1})
    for tag,value in data["cuts"]:
        v = Q(value)
        need(v >= 0 and degree(tag)==n and atom(tag).get((),0)==0, "central cut")
        accumulate(base,atom(tag),-v)
    orbit_cache = {}
    orbit_size = {}
    def orbit(M):
        if M not in orbit_cache:
            om = {tuple(sorted(edge(h[a],h[b]) for a,b in M)) for h in G}
            key = min(om)
            orbit_size[key] = len(om)
            for u in om:
                orbit_cache[u] = key
        return orbit_cache[M]
    # Extra deductions from central residual, aggregated per matching orbit.
    used = Counter()
    for code,I,J,value in data["local"]:
        cs = cycles(as_perm(code,n))
        need(all(len(c)==2 for c in cs) and 2*len(cs)==n, "perfect matching")
        K = [edge(*c) for c in cs]
        need(0<I<1<<len(K) and 0<J<1<<len(K) and not I&J and Q(value)>=0, "local cut")
        for sub in range(1<<len(K)):
            if sub & ~J:
                continue
            M = as_matching(K[j] for j in range(len(K)) if (I|sub)>>j & 1)
            used[orbit(M)] += Q(value)*(-1)**bin(sub).count("1")
    by_g = defaultdict(dict)
    for code,pattern,value in data["routes"]:
        need(Q(value)>0 and pattern not in by_g[code], "routing multiplier")
        by_g[code][pattern] = Q(value)
    seen = {G[0]}
    min_mass = None
    eps = Q(1,10**10)
    for code, weights in by_g.items():
        g = as_perm(code,n)
        need(g in G, "group membership")
        cg = {conjugate(g,h) for h in G}
        cg |= {inv(v) for v in cg}
        need(seen.isdisjoint(cg), "class intersection")
        seen.update(cg)
        N = len(cg)
        cs = cycles(g)
        ls = tuple(map(len,cs))
        m = sum(ls)
        s = cap_root(ls, limit)
        need(0<s<=1, "class cap")
        choices,edges = routes(g,set(weights))
        occ = Counter(edge(i,g[i]) for i in range(n) if g[i]!=i)
        mass = sum(weights.values())
        min_mass = mass if min_mass is None else min(min_mass,mass)
        dist = Counter()
        for pat, w in weights.items():
            for M in choices[pat]:
                dist[M] += (1-eps)*w/(mass*len(choices[pat]))
        for e in edges:
            dist[(e,)] += eps*occ[e]/m
        need(sum(dist.values())==1, "routing probabilities")
        coverage = Counter()
        for M,w in dist.items():
            for e in M:
                coverage[e] += w
        mx = max(2*coverage[e]/occ[e] for e in edges)
        av = 2*sum(len(M)*w for M,w in dist.items())/m
        need(0 <= av <= mx <= 1 and m*(mx-av) <= 1, "edge coverage")
        correction = 1+(1/s-1)*m*(mx-av)
        for M,w in dist.items():
            used[orbit(M)] += N*mass*w*s**(m-2*len(M))*correction
    need(seen == set(G), "class coverage")
    debit = Q(0)
    for typ,count in classes(n).items():
        a = base[typ]
        if not typ:
            need(a == 0, "zero constant")
        elif any(k != 2 for k in typ):
            debit += abs(a)
        else:
            per_entry = Q(a,count)
            rest = count
            for o,b in used.items():
                if len(o) == len(typ):
                    sz = orbit_size[o]
                    rest -= sz
                    debit += max(0,b-sz*per_entry)
            need(rest >= 0, "matching orbit sizes")
            debit += max(0,-rest*per_entry)
    need(debit < Q(1,1000) and min_mass >= 1+debit, "group residual")
    margin = Q(9,8) if n==10 else Q(126,125)
    need(min_mass/(1+debit)>margin, "rounded certified factor")
    return margin


def log_interval(x):
    x = Q(x)
    need(x >= 1, "log domain")
    def local(y):
        u = (y-1)/(y+1)
        h = 24
        a = sum((2*u**(2*j+1)/(2*j+1) for j in range(h)), Q(0))
        return a, a+2*u**(2*h+1)/((2*h+1)*(1-u*u))
    j = 0
    while x >= 2:
        x /= 2
        j += 1
    a,b = local(x)
    c,d = local(Q(2))
    return a+j*c,b+j*d


def tail(G):
    n = len(G[0])
    order = len(G)
    chain = (n,n-1,n-2,order//(n*(n-1)*(n-2)))
    # Pick and verify an ordered base.
    H = G
    for k in chain:
        j = next((i for i in range(n) if len({g[i] for g in H}) == k),None)
        need(j is not None, "stabilizer orbit")
        H = [g for g in H if g[j] == j]
    need(len(H)==1 and len({g[:2] for g in G})==n*(n-1), "base / two-transitivity")
    al = [Q(k-1,n-1) for k in chain]
    vs = [1/a-1 for a in al]
    w = Q(3,2)
    v0 = max(v for v in vs if v<w)
    need(sum(w-v for v in vs if v<w) >=
         sum((v-w)*((n+v0)/(n+v))**2 for v in vs if v>w), "concavity")
    d = Q(4733,1000) if n==9 else Q(71,20)
    K = prod(1+a*(d-1) for a in al)
    L = n*(1+1/d)*log_interval(1+d)[0] + sum(log_interval(j)[0] for j in range(n,2*n))
    L -= n*sum(Q(1,j) for j in range(1,n)) + 2*n*log_interval(2)[1]
    need(L >= log_interval(K)[1], "tail crossing")
    need(d>=3 and log_interval(4)[1]<Q(3,2) and Q(n,2)>len(chain), "tail slope")
    need(K < (149 if n==9 else 48), "tail endpoint")
    return K


def six_consequence(G):
    # Compare the 3+3 partition model of S6 with an explicit index-two subgroup.
    # A conjugating bijection is reconstructed from the images of three anchors.
    U = set(range(6))
    blocks = [frozenset(s) for s in combinations(range(6),3) if 0 in s]
    def act(p):
        h = []
        for s in blocks:
            v = frozenset(p[i] for i in s)
            h.append(blocks.index(v if 0 in v else U-v))
        return tuple(h)
    S = {act(p) for p in permutations(range(6))}
    # In Aut(S6) the thirty involutions moving six points generate this S6.
    C = [g for g in G if sorted(map(len,cycles(g))) == [2,2,2]]
    need(len(S)==720 and len(C)==30, "S6 data")
    # Each of the two conjugacy classes in S6 containing 15 such involutions
    # encodes the complete graph on six letters via its transposition products.
    # Try images of the five adjacent Coxeter generators, testing their action.
    gens = []
    for i in range(5):
        p = list(range(6))
        p[i],p[i+1] = p[i+1],p[i]
        gens.append(act(p))
    def compose(g,h):
        return tuple(g[i] for i in h)
    def product_order(a,b):
        v = compose(a,b)
        lengths = [len(c) for c in cycles(v)]
        if not lengths:
            return 1
        return 2 if all(x==2 for x in lengths) else 3 if all(x==3 for x in lengths) else 0
    def find(chosen):
        if len(chosen)==5:
            for start in range(10):
                f = {0:start}
                queue = [0]
                ok = True
                for i in queue:
                    for g,h in zip(gens,chosen):
                        a,b = g[i],h[f[i]]
                        if a in f and f[a]!=b:
                            ok = False
                            break
                        if a not in f:
                            f[a]=b
                            queue.append(a)
                    if not ok:
                        break
                if ok and len(f)==len(set(f.values()))==10:
                    return tuple(f[i] for i in range(10))
            return None
        for h in C if chosen else C[:1]:
            if all(product_order(g,h)==(3 if i==len(chosen)-1 else 2)
                   for i,g in enumerate(chosen)):
                f = find(chosen+[h])
                if f is not None:
                    return f
        return None
    f = find([])
    need(f is not None and {conjugate(g,f) for g in S} <= set(G), "S6 inclusion")


def cmul(z,w):
    a,b = z
    c,d = w
    return a*c-b*d,a*d+b*c


def dot(v,w):
    t = [cmul((a,-b),z) for (a,b),z in zip(v,w)]
    return sum(a for a,b in t),sum(b for a,b in t)


def permanent(A):
    n = len(A)
    d = [(0,0)]*(1<<n)
    d[0] = (1,0)
    for m in range(1,1<<n):
        i = bin(m).count("1")-1
        vals = [cmul(A[i][j],d[m^(1<<j)]) for j in range(n) if m>>j&1]
        d[m] = sum(a for a,b in vals),sum(b for a,b in vals)
    return d[-1]


def sanity(G,beta):
    n = len(G[0])
    one,z,ii = (1,0),(0,0),(0,1)
    base = [[one,one,z],[one,z,one],[z,one,ii]]
    for pad in (0,1,4):
        V = [base[j%3]+[(pad,0) if i==j else z for i in range(n)] for j in range(n)]
        A = [[dot(v,w) for w in V] for v in V]
        d = 2+pad**2
        need(all(A[i][i]==(d,0) for i in range(n)), "Gaussian integer norms")
        need(cmul(cmul(A[0][1],A[1][2]),A[2][0])[1]!=0, "nonreal triangle")
        P,im = permanent(A)
        need(im==0 and P>=d**n, "Gram permanent")
        X = [[a*a+b*b for a,b in row] for row in A]
        @lru_cache(None)
        def ms(vertices,r):
            if r==0:
                return 1
            if len(vertices)<2*r:
                return 0
            a,rest = vertices[0],vertices[1:]
            return ms(rest,r)+sum(X[a][b]*ms(rest[:i]+rest[i+1:],r-1)
                                  for i,b in enumerate(rest))
        s = [Q(ms(tuple(range(n)),r),d**(2*r)) for r in range(1,n//2+1)]
        need(1+s[0]/3+beta*sum(Q(2,5)**j*x for j,x in enumerate(s[1:]))<=Q(P,d**n),
             "matching test on Gaussian integers")
        scale = 1<<40
        tot = 0
        for g in G:
            v = scale**2*prod(X[i][j] for i,j in enumerate(g))
            h = isqrt(v)
            tot += h+(h*h<v)
        need(tot<=scale*P, "absolute group sum on Gaussian integers")


def simplex_example():
    n=10
    A = [[(9 if i==j else -1,0) for j in range(n)] for i in range(n)]
    p,im = permanent(A)
    val = Q(p,9**n)
    R = sum(Q(factorial(n),factorial(n-2*r)*2**r*factorial(r))*
            (Q(2,3*81))**r for r in range(n//2+1))
    need(im==0 and val<R, "negative simplex obstruction")
    return val


def main():
    need(not any(isinstance(t,ast.Assert) for t in ast.walk(ast.parse(
        Path(__file__).read_text(encoding="utf-8")))), "bare assertion")
    beta = matching_certificate()
    print("matching beta =",beta)
    for n in (10,9):
        G = projective(n)
        lim = Q(48) if n==10 else Q(41,10)
        factor = group_certificate(G,lim)
        K = tail(G)
        sanity(G,beta)
        if n==10:
            six_consequence(G)
        print("degree",n,"order",len(G),"low through",lim,
              "excess factor >",factor,"tail from",K)
    print("negative simplex n=10 permanent =", simplex_example())
    print("PASS: (10,5) and (10,7) complete; (9,9) partial")


if __name__ == "__main__":
    main()
