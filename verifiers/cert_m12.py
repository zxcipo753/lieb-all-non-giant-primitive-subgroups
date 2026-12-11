#!/usr/bin/env python3
"""Exact certificate for the natural Mathieu group on twelve points. Python 3.8+."""
from array import array
from base64 import b85decode
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, isqrt, prod
import json
import zlib


def need(ok, description):
    if not ok:
        raise ArithmeticError(description)


N = 12
POINTS = bytes(range(N))
EDGES = tuple(combinations(POINTS, 2))
EDGE_ID = {edge: i for i, edge in enumerate(EDGES)}
GENERATORS = (
    (2,3,1,5,6,4,8,9,7,10,11,12), (1,4,7,3,6,9,2,5,8,10,11,12),
    (1,9,5,6,2,7,8,4,3,10,11,12), (10,2,3,7,6,5,4,9,8,1,11,12),
    (1,2,3,8,9,7,6,4,5,11,10,12), (1,2,3,7,8,9,4,5,6,10,12,11),
)
GENS = tuple(bytes(i-1 for i in g) for g in GENERATORS)


def inverse(p):
    return bytes(p.index(i) for i in POINTS)


def cycles(p):
    used = set()
    result = []
    for i in POINTS:
        if i not in used:
            c = []
            while i not in used:
                c.append(i)
                used.add(i)
                i = p[i]
            result.append(tuple(c))
    return result


def group_and_classes():
    need(all(bytes(sorted(g)) == POINTS for g in GENS), "permutation generators")
    maps = [bytes.maketrans(POINTS, g) for g in GENS]
    group, seen = [POINTS], {POINTS}
    for p in group:
        for t in maps:
            q = p.translate(t)
            if q not in seen:
                seen.add(q)
                group.append(q)
    need(len(group) == len({p[:5] for p in group}) == 95040, "ordered five-point bases")
    steps = [(inverse(g), t) for g, t in zip(GENS, maps)]
    classes = []
    while seen:
        p = min(seen)
        orb = [p]
        seen.remove(p)
        for q in orb:
            for h, t in steps:
                r = bytes(q[i] for i in h).translate(t)
                if r in seen:
                    seen.remove(r)
                    orb.append(r)
        classes.append((p, len(orb)))
    need(len(classes) == 15 and sum(n for p,n in classes) == 95040, "Mathieu conjugacy classes")
    return group, classes


def graph_order(edges):
    """List the vertices of each path/cycle consecutively, then the unused vertices."""
    adj = {}
    for e in edges:
        i,j = EDGES[e]
        adj.setdefault(i, []).append(j)
        adj.setdefault(j, []).append(i)
    need(all(len(v) <= 2 for v in adj.values()), "path or cycle components")
    unused, components = set(adj), []
    while unused:
        i = min(unused, key=lambda j:(len(adj[j]), j))
        path = [i]
        unused.remove(i)
        j = min(adj[i])
        while j in unused:
            path.append(j)
            unused.remove(j)
            choices = [v for v in adj[j] if v != path[-2]]
            if not choices:
                break
            j = choices[0]
        components.append(((len(adj[i]) == 2, len(path)), path))
    components.sort()
    order = bytes(v for kind,path in components for v in path) + bytes(i for i in POINTS if i not in adj)
    return tuple(kind for kind,path in components), order


class GraphOrbits:
    def __init__(self, group):
        # An ordered five-point image determines the inverse on all twelve labels.
        self.trans = {g[:5]: inverse(g) for g in group}
        self.reps = [POINTS[:5] + bytes(t) for t in permutations(POINTS[5:])]
        self.index = {p:i for i,p in enumerate(self.reps)}

    def normal(self, p):
        h = self.trans[p[:5]]
        return POINTS[:5]+bytes(h[i] for i in p[5:])

    @lru_cache(None)
    def catalogue(self, shape):
        missing = N - sum(k for cyclic,k in shape)
        blocks = shape + ((False,1),)*missing
        order = prod(factorial(a) for a in Counter(blocks).values())
        generators, last, start = [], {}, 0
        for kind in blocks:
            cyclic,k = kind
            part = list(range(start,start+k))
            if k > 1:
                p = list(POINTS)
                p[start:start+k] = part[::-1]
                generators.append(p)
                order *= 2
            if cyclic:
                p = list(POINTS)
                p[start:start+k] = part[1:] + part[:1]
                generators.append(p)
                order *= k
            if kind in last:
                h = last[kind]
                p = list(POINTS)
                p[h:h+k],p[start:start+k] = part,list(range(h,h+k))
                generators.append(p)
            last[kind] = start
            start += k
        if missing >= 7:
            return array('h',[0])*5040, [factorial(N)//order]
        orbit = array('h',[-1])*5040
        sizes = []
        for i,r in enumerate(self.reps):
            if orbit[i] >= 0:
                continue
            number = len(sizes)
            orbit[i] = number
            queue = [r]
            for p in queue:
                for a in generators:
                    q = self.normal(bytes(p[k] for k in a))
                    j = self.index[q]
                    if orbit[j] < 0:
                        orbit[j] = number
                        queue.append(q)
            size,rem = divmod(len(queue)*95040,order)
            need(rem == 0, "graph orbit-stabilizer")
            sizes.append(size)
        need(sum(sizes)*order == factorial(N), "graph census")
        return orbit,sizes

    @lru_cache(None)
    def at(self, edges):
        shape,p = graph_order(edges)
        ids,sizes = self.catalogue(shape)
        j = ids[self.index[self.normal(p)]]
        return (shape,j),sizes[j]


def graph_data(group, classes):
    where = GraphOrbits(group)
    id_of, reps, sizes, cuts = {}, [], [], []
    for p, n in classes[1:]:
        used = Counter(EDGE_ID[tuple(sorted((i,p[i])))] for i in POINTS if p[i] != i)
        edges = sorted(used)
        index = {}
        for k in range(1,min(6,len(edges))+1):
            for subset in combinations(edges,k):
                key,size = where.at(subset)
                if key not in id_of:
                    id_of[key] = len(reps)
                    reps.append(subset)
                    sizes.append(size)
                index[subset] = id_of[key]
        pairs = set()
        for part,j in index.items():
            if any(mult == 2 and e not in part for e,mult in used.items()):
                continue
            other = tuple(e for e in edges if used[e] == 2 or e not in part)
            if other in index:
                pairs.add(tuple(sorted((j,index[other]))))
        need(pairs, "two nonempty halves of a cycle graph")
        cuts.append(pairs)
    children = [Counter() for m in reps]
    for j,m in enumerate(reps):
        if len(m) == 1:
            continue
        for i,e in enumerate(m):
            parent = m[:i] + m[i+1:]
            h = id_of[where.at(parent)[0]]
            children[h][j] += 1
    return reps,sizes,cuts,children


def partitions(n, top=None):
    if not n:
        yield ()
    for k in range(min(n,top if top is not None else n),0,-1):
        for tail in partitions(n-k,k):
            yield (k,) + tail


def shape(parts):
    return tuple(sorted((k for k in parts if k > 1),reverse=True))


@lru_cache(None)
def class_sizes(n):
    return {shape(p):factorial(n)//prod(k**a*factorial(a) for k,a in Counter(p).items())
            for p in partitions(n)}


SHAPES = tuple(s for s in class_sizes(N) if s)
SHAPE_ID = {s:i for i,s in enumerate(SHAPES)}
D = len(SHAPES)
MATCH = [None] + [SHAPE_ID[(2,)*j] for j in range(1,7)]
TRI = SHAPE_ID[(3,)]


def convolution(a,b):
    out = Counter()
    for s,x in a.items():
        for t,y in b.items():
            out[shape(s+t)] += x*y
    return out


def determinant(n):
    return {s:(-1)**(sum(s)-len(s))*z for s,z in class_sizes(n).items()}


def difference(a,b):
    out = Counter(a)
    out.subtract(b)
    return out


def solve(a,b):
    n = len(b)
    rows = [[F(v) for v in row]+[F(t)] for row,t in zip(a,b)]
    for j in range(n):
        i = next((i for i in range(j,n) if rows[i][j]),None)
        need(i is not None,"interpolation pivot")
        rows[j],rows[i] = rows[i],rows[j]
        piv = rows[j][j]
        rows[j] = [v/piv for v in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                t = rows[i][j]
                rows[i] = [v-t*w for v,w in zip(rows[i],rows[j])]
    ans = [row[-1] for row in rows]
    need(all(sum(x*y for x,y in zip(row,ans)) == c for row,c in zip(a,b)), "interpolation identity")
    return ans


@lru_cache(None)
def crossing(n,b,s):
    p = list(range(n))
    i = 0
    for k in s:
        p[i:i+k] = list(range(i+1,i+k))+[i]
        i += k
    counts = [0]*(b+1)
    for subset in combinations(range(n),b):
        counts[sum(p[i] not in subset for i in subset)] += 1
    return tuple(F(c,comb(n,b)) for c in counts)


@lru_cache(None)
def atom(word):
    if '*' in word:
        out = {():1}
        for w in word.split('*'):
            out = convolution(out,atom(w))
        return out
    tag = word[0]
    n,*args = map(int,word[1:].split('.'))
    need(1 <= n <= N and tag in ('I','D','M','L','F','W','V','S'),"block polynomial")
    nargs = 0 if tag in ('I','D') else 2 if tag in ('W','V') else 1
    need(len(args) == nargs,"block polynomial parameters")
    if tag == 'I': return {():1}
    if tag == 'D': return determinant(n)
    k = args[0]
    if tag == 'M':
        need(1 <= k and 2*k <= n,"matching size")
        return {(2,)*k:1}
    if tag in ('L','F','W','V'):
        need(1 <= k < n,"proper block cut")
    if tag == 'L': return difference(class_sizes(n),convolution(class_sizes(k),class_sizes(n-k)))
    if tag == 'F': return difference(convolution(determinant(k),determinant(n-k)),determinant(n))
    if tag in ('W','V'):
        j = args[1]
        need(1 <= j <= min(k,n-k),"crossing count")
        return {s:v*crossing(n,k,s)[j]*((-1)**(j+sum(s)-len(s)) if tag == 'V' else 1)
                for s,v in class_sizes(n).items()}
    need(tag == 'S' and 1 <= k <= n,"spectral polynomial")
    js = (0,) + tuple(range(2,n+1))
    a = [[F(comb(h,j),comb(n,j))*F(n,h)**j if j <= h else 0 for j in js] for h in range(1,n+1)]
    co = solve(a,[int(h == k) for h in range(1,n+1)])
    out = Counter()
    for j,c in zip(js,co):
        for s,v in determinant(j).items():
            out[s] += c*v
    return out


@lru_cache(None)
def central(word):
    need(sum(int(w[1:].split('.')[0]) for w in word.split('*')) == N,"total block size")
    a = atom(word)
    need(a.get((),0) == 0,"central constant at the identity")
    row = {SHAPE_ID[s]:-F(v,class_sizes(N)[s]) for s,v in a.items() if s and v}
    scale = max(map(abs,row.values()))
    return {i:v/scale for i,v in row.items()}


PREC = 1 << 75


def down(x):
    return F(x*PREC//1,PREC)


def up(x):
    return -down(-x)


@lru_cache(None)
def unit_log(t):
    z = (t-1)/(t+1)
    need(0 <= z <= F(1,3),"logarithm range")
    z2 = z*z
    term,acc = z,F(0)
    for j in range(33):
        acc += 2*term/(2*j+1)
        term *= z2
    return down(acc),up(acc+2*term/(67*(1-z2)))


@lru_cache(None)
def logs(t):
    t = F(t)
    need(t>0,"positive logarithm argument")
    if t < 1:
        lo,hi = logs(1/t)
        return -hi,-lo
    k = t.numerator.bit_length()-t.denominator.bit_length()
    if t < 2**k:
        k -= 1
    a,b = unit_log(t/(2**k))
    h,j = unit_log(F(2))
    return a+k*h,b+k*j


def sqrt_up(x):
    x = F(x)
    m = isqrt(x.numerator*PREC**2//x.denominator)
    return F(m + int(m*m*x.denominator < x.numerator*PREC**2),PREC)


C0 = sum(logs(j)[0] for j in range(12,24))-12*sum(F(1,j) for j in range(1,12))-24*logs(2)[1]


def f_bounds(d):
    a,b = logs(1+d)
    return (1+1/d)*a,(1+1/d)*b


@lru_cache(None)
def radial_parameters(l,u):
    a,b = 1+l/6,1+u/6
    fa = f_bounds(a)
    fb = f_bounds(b)
    f1 = f_bounds(F(1))[0]
    deriv = 1/a-logs(1+a)[1]/a**2
    beta = up((fa[1]-f1-deriv*(a-1))/(a-1)**2)
    # An affine lower bound on log(P) before the variance correction.
    slope = (fb[0]-fa[0])/(u-l)
    intercept = C0+12*(fa[0]-l*slope)
    linear = 12*slope+2/(52*(1+sqrt_up(11*u/6)/21))
    return intercept,linear,beta


class System:
    """Each row is lhs <= rhs. Variables are orbit sums, never orbit averages."""
    def __init__(self, group, classes):
        self.reps,self.sizes,self.cuts,self.children = graph_data(group,classes)
        self.orders = [n for p,n in classes[1:]]
        self.offset = D+len(self.reps)
        self.goal = [-1]*D+[0]*len(self.reps)+[1]*len(self.orders)
        self.upper = [class_sizes(N)[s] for s in SHAPES]+self.sizes+self.orders
        self.lower = [-class_sizes(N)[s] if s != (2,)*len(s) else 0 for s in SHAPES]
        self.lower += [0]*(len(self.reps)+len(self.orders))
        self.matchings = {}
        for k in range(1,7):
            indices = [j for j,m in enumerate(self.reps) if len(m)==k
                       and len({v for e in m for v in EDGES[e]}) == 2*k]
            need(sum(self.sizes[j] for j in indices) == class_sizes(N)[(2,)*k],
                 "all matching orbits")
            self.matchings[k] = indices
        wedges = [j for j,m in enumerate(self.reps) if len(m)==2 and j not in self.matchings[2]]
        need(len(wedges)==1 and self.sizes[wedges[0]]==660,"all wedges")
        self.wedge = D+wedges[0]

    def row(self, key, l, u):
        op,*args = key
        E,S,W = MATCH[1],MATCH[2],self.wedge
        mid = (l+u)/2
        if op == 'atom':
            return central(args[0]),0
        if op == 'lo': return {E:-1},-l
        if op == 'hi': return {E:1},u
        if op == 'matching':
            k,sign = args
            need(sign in (-1,1),"matching identity sign")
            row = {D+j:-sign for j in self.matchings[k]}
            row[MATCH[k]] = sign
            return row,0
        if op == 'moment':
            j, = args
            if j == 0:
                r = F(65,132)
                return {S:1,W:1,E:-r*(l+u)},-r*l*u
            if j == 1:
                return {S:-1,W:-1,E:mid-F(1,2)},mid*mid/2
            if j == 2:
                return {S:-4,W:-2,TRI:-3,E:4*mid-2},2*mid*mid
            if j == 3:
                r = F(5,3)
                return {S:4,W:2,E:-r*(l+u)},-r*l*u
            need(j == 4,"second moment identity")
            r = F(67,66)
            return {S:-2,TRI:-3,E:2*r*mid-2},r*mid*mid
        if op == 'extend':
            h,num,den = args
            q = F(num,den)
            need(q >= 0 and self.children[h],"extension and tangent")
            k = len(self.reps[h])
            row = {D+j:c for j,c in self.children[h].items()}
            row[D+h] = (k+1)*q-u
            return row,self.sizes[h]*q**(k+1)
        if op == 'subset':
            h,j = args
            need(j in self.children[h],"edge deletion")
            return {D+j:F(self.sizes[h],self.sizes[j]),D+h:-1},0
        if op == 'split':
            c,j,h,num,den = args
            q = F(num,den)
            need(q > 0 and (j,h) in self.cuts[c],"complementary edge split")
            n = self.orders[c]
            row = Counter({self.offset+c:1})
            row[D+j] -= n*q/(2*self.sizes[j])
            row[D+h] -= n/(2*q*self.sizes[h])
            return row,0
        need(op == 'radial',"certificate row type")
        p, = args
        need(p >= 1,"exponential support point")
        a,b,beta = radial_parameters(l,u)
        r = F(5,3)*beta
        row = dict.fromkeys(range(D),-1)
        row[E] += p*(b-r*(l+u))
        row[S] += 4*p*beta
        row[W] = 2*p*beta
        return row,1-p*(1+a-logs(p)[1]+r*l*u)

    def bound(self, l, u, prices):
        residual = list(map(F,self.goal))
        bound = F(0)
        for key,weight in prices:
            need(weight >= 0,"nonnegative certificate price")
            row,rhs = self.row(key,l,u)
            bound += weight*rhs
            for j,v in row.items():
                residual[j] -= weight*v
        return bound+sum(v*(hi if v>=0 else lo)
                         for v,lo,hi in zip(residual,self.lower,self.upper))


def end_ranges(classes):
    # At small edge mass use weighted AM-GM on each moved undirected edge.
    left = F(1,4)
    coeff = F(0)
    for p,n in classes[1:]:
        ls = [len(c) for c in cycles(p) if len(c)>1]
        m = sum(ls)
        need(m >= 8,"minimum motion")
        coeff += n*2**ls.count(2)*(left/m)**(m//2)/left
    need(coeff < F(1,11),"small-energy bound")
    slope = (f_bounds(F(12))[0]-f_bounds(F(1))[0])/11
    angular = F(1,52)/(1+F(11,21))
    need(slope > 0 and C0+12*f_bounds(F(1))[0]+98*(slope+angular)>logs(95040)[1],
         "large-energy chord")


def check_design(group):
    seeds = set(combinations(POINTS,6))
    orbits = []
    while seeds:
        seed = min(seeds)
        blocks = {tuple(sorted(g[i] for i in seed)) for g in group}
        seeds.difference_update(blocks)
        orbits.append(blocks)
    need(sorted(map(len,orbits)) == [132,792],"six-set orbits")
    blocks = min(orbits,key=len)
    counts = Counter(s for b in blocks for s in combinations(b,5))
    need(len(counts)==comb(N,5) and set(counts.values())=={1},"Steiner five-design")
    need(all(tuple(i for i in POINTS if i not in b) in blocks for b in blocks),"complementary hexads")
    b = min(blocks)
    rest = tuple(i for i in POINTS if i not in b)
    fixing = 0
    for t in permutations(rest):
        p = list(POINTS)
        for i,j in zip(rest,t):
            p[i] = j
        fixing += all(tuple(sorted(p[i] for i in h)) in blocks for h in blocks)
    need(fixing == 1,"a hexad has trivial pointwise stabilizer")


@lru_cache(None)
def character(beta, cycle_lengths):
    if not cycle_lengths:
        return 1
    k = cycle_lengths[0]
    value = 0
    for j,b in enumerate(beta):
        t = b-k
        if t >= 0 and t not in beta:
            rest = beta[:j]+beta[j+1:]
            sign = (-1)**sum(t < a < b for a in rest)
            value += sign*character(tuple(sorted(rest+(t,),reverse=True)),cycle_lengths[1:])
    return value


def representation_check(group, classes):
    census = Counter()
    for p,n in classes:
        census[tuple(sorted(map(len,cycles(p)),reverse=True))] += n
    decomposition = []
    for partition in partitions(N):
        beta = tuple(a+len(partition)-1-i for i,a in enumerate(partition))
        total = sum(n*character(beta,s) for s,n in census.items())
        m,rem = divmod(total,95040)
        need(not rem and m>=0,"fixed-space multiplicity")
        if m:
            dim = character(beta,(1,)*N)
            content = sum(j-i for i,row in enumerate(partition) for j in range(row))
            decomposition.append((partition,m,dim,content))
    expected = [
        ((12,),1,1,66), ((6,6),1,132,24), ((6,2,2,2),1,1925,6),
        ((4,4,4),1,462,6), ((4,4,1,1,1,1),1,1925,-6),
        ((3,3,3,3),1,462,-6), ((2,2,2,2,2,2),1,132,-24), ((1,)*12,1,1,-66)]
    need(decomposition==expected and sum(m*d for _,m,d,_ in decomposition)==5040,
         "induced decomposition")

    # Independent spectral calculation on the 5,040 right-action cosets.
    cos = GraphOrbits(group)
    adjacency = array('H')
    for p in cos.reps:
        t = bytearray(p)
        for i,j in EDGES:
            t[i],t[j] = t[j],t[i]
            adjacency.append(cos.index[cos.normal(bytes(t))])
            t[i],t[j] = t[j],t[i]
    powers = [[1]+[0]*5039]
    roots = (66,24,6,-6,-24,-66)
    for _ in roots:
        prev = powers[-1]
        powers.append([sum(prev[j] for j in adjacency[k:k+66]) for k in range(0,len(adjacency),66)])
    poly = [1]
    for r in roots:
        poly = [a-r*b for a,b in zip([0]+poly,poly+[0])]
    need(all(sum(a*v for a,v in zip(poly,c))==0 for c in zip(*powers)), "coset annihilating polynomial")
    mult = solve([[r**j for r in roots] for j in range(len(roots))],
                 [5040*p[0] for p in powers[:-1]])
    need(mult == [1,132,2387,2387,132,1],"coset transposition multiplicities")


def gmul(z,w):
    a,b = z
    c,d = w
    return a*c-b*d,a*d+b*c


def permanent(a):
    n = len(a)
    values = [(0,0)]*(1<<n)
    values[0] = (1,0)
    for s in range(1,1<<n):
        i = bin(s).count('1')-1
        re,im = 0,0
        bits = s
        while bits:
            bit = bits & -bits
            x,y = gmul(values[s^bit],a[i][bit.bit_length()-1])
            re += x
            im += y
            bits -= bit
        values[s] = re,im
    return values[-1]


def gram_sanity(group):
    public = (((1,0),(1,0),(0,0)),((1,0),(0,0),(1,0)),((0,0),(1,0),(0,1)))
    in_window = 0
    for private,extra in ((1,False),(2,False),(2,True),(3,False)):
        vectors = [list(public[i%3]) for i in POINTS]
        if extra:
            vectors[0][0] = (1,1)
            vectors[4][2] = (1,-1)
        a = []
        for i,u in enumerate(vectors):
            row = []
            for j,w in enumerate(vectors):
                terms = [gmul((v[0],-v[1]),y) for v,y in zip(u,w)]
                row.append((sum(t[0] for t in terms)+(private**2 if i==j else 0),
                            sum(t[1] for t in terms)))
            a.append(row)
        phase = gmul(gmul(a[0][1],a[1][2]),a[2][0])
        need(phase[1]!=0, "nonreal triangle in a Gaussian-integer Gram matrix")
        per,im = permanent(a)
        denom = prod(a[i][i][0] for i in POINTS)
        in_window += F(1121,200) < F(per,denom) < 558
        need(im==0 and per>=denom,"full Gram permanent")
        scale = 1<<35
        mags = []
        for row in a:
            upper = []
            for x,y in row:
                z = (x*x+y*y)*scale**2
                q = isqrt(z)
                upper.append(q+int(q*q<z))
            mags.append(upper)
        re,imag,absolute = 0,0,0
        for p in group:
            term = (1,0)
            modulus = 1
            for i,j in enumerate(p):
                term = gmul(term,a[i][j])
                modulus *= mags[i][j]
            re += term[0]
            imag += term[1]
            absolute += modulus
        need(imag==0 and 0<=re<=per and re*scale**N<=absolute<=per*scale**N,
             "signed and absolute Mathieu sums on exact Gram data")
    need(in_window>0,"Gram examples inside the middle window")
    return in_window


# BEGIN FINITE CERTIFICATE
# zlib-compressed ASCII JSON: common denominator, row descriptors, closed cells.
# Each cell stores its right endpoint and (row index, nonnegative numerator) pairs.
# Data are decoded by json.loads, never executed.
CERTIFICATE = (
    b"c-oA;&5ky^lAU)iXV@rjC;!R0AwWQDbb$T_4Gr41U<=TXVYLBYzT;UzX4RWyR{Qj>E$v{w%uFU3jEJ=&_|M_``M<A!{^!5_%fJ5j"
    b"|N6JDzx^-yAO2nbEB?bj*}wh@fBTPLKU@CsZiyc)<sbfCv6jC-<@F!_UHufP??38c{y!hBcJ)8}hkWQtEq-U(!roT@O50D;Njyya"
    b"_w-l#Dg4I}|H@B6c?#-J!GECpzt_*7{XJZNh3x^6#-lVHrR6BCM`=4s`#~D4-+%v*Z5Nqflf<XsW9V!s!#{lf>(LxF+~5EDXwLj*"
    b"{wtqb_6c|Y;4p`N{N(MI|MWKh)cWU_){j>?HuF&bbpGj@zWn&{A%0yI)~Z{^`LE|kQ}gR!q#w&Bo*p{=dguJ}+wOPHzdu<1Wk9Al"
    b"{Ms6Ar0##-F5$-iKd$)uFL(L-eXG|ilCJorIh~sS{96z3KKO;7l#@1~<xe>(!@o-rzx*ox@~iwktM><0v;KAZ;rxz&PlsQ9x21Di"
    b"Jb&KuF|@z6?f3li+E(W7viDf-*AJ)HFH=dKemEcHAAf0^)9bbQx1XNg;>V=h+sa?@v{>)9cpUD#@wXoyN9NBjFY)#%>QdlakF;pl"
    b"PMi48dH?se`q!zaKimHQEq>l0`V{~7VVBp>y<ft6EVq_p@82qXZ#n)TbK9~Be=eH6@$|a+Jf8V{+j8sr!@HH2O@6i<KXf_0M|m^m"
    b"yzTTc%lYlf`R&U2)0gv0*ZaNVspa_D>Qo8)3#cW&w3L0HK>o{Tt-p-b&$j*1rz$x0_%eCxdF-nXayW}$uHFai&u=gJ=a-lK^UF*A"
    b"IX}YTJGXn=e2C*&oZJ<9JS+0!<@v=7YHkLly`vwi`O#8dEUtDhv{TFRvFdAAnvHoAzCF{LHJkX)>kp0()Lw?Qy*_AL*4N9A;>(Z9"
    b"LHPD|?fiD_^bY;rj2_~n%h7Ke{2|V=MmFK*3H4iDZsOxp)KkCp;L?AK_p6URw{s`$+(|ok(qF7BwdBW|MfgwWUjFQlGESS*m}}-C"
    b"tfwpM>B@Gxa%@-r6K?)t0{@U7u8&7~db$2I*MG<l*Qb~3)A9QJ^8ER<{JbH({2;&mAiw_L^hCa29y%&7cP=llR$gvg6c;((pd301"
    b"2lat8y-3qRn*Rz%X*^2vL0Vp<Ws}Cgws($yZEqEyySs}HSEZ*Y?^os1Rrx6@`yI>v!}4i6BC7jU^>o#T&Hgjk5Kiv;M>OK!zF=2M"
    b"&sf9Rm;M<}IL48FKEQm6(}Toc0u##xWbQoO(%JUnU9Q%%ySK#Y_2tU;?5E~@hy;GO<rUERr8)lAe0t;Ww$oi-{P5L!c8sU^&)FB3"
    b"9Uab5&)N27^M5vPV?0|o`*t?`IXA?!>-K1izqGydnU0^Ueoll#+plkb3h4iAICc2qK&;lyula7+`%B+C;`oH=dyyR4;&1DJUT_E7"
    b"&cA;dxb$<0{L*&1<@<a}Ym$fa(;UA=dixeU`aizJ5LR<O**D(ytzC{kJ%$+`ZRy-*ew#hkU&mhaQPJLw`S-@RS1GS=aoDQ8Wo=OB"
    b"9^b!G`ei<*_YZZL{Y|$3(L0Eb-qvh8x>l=g^P<!c@0k*QX*>Py@4x)+{UPJ}n5UL<zEL@hkH^>#;`cFFOYG5bYm&Voo<2hQHcs}t"
    b"B!93MaXyR7LHzne$M4AF93M6Pz-CTQ`y=4~()=<5exh*Um$u{Y4(50JxzJB7<#?O9SpWTN+skVmhPSJye|%cg{RJYM4S&uJ@!Zi1"
    b"4)xu3+K&4>dbry1n>d}t`5@i{3$x+)is^tDPw_v!UH|8FhxCdcuEzY=i#Q*||MYf`m$yi#QCd^+AU^h=&l6|)@~6+1Uwok1vfn(v"
    b"jcop5B%ONm&Hf<%5Bb>F`xB?vNtl<WINty5J=5viPH{Yo(^;Gk;+Mh7zYbPD4_5wVRPxaQoGqs(&gUo2r@1wb;H|`G8*QBZsPR`i"
    b"_w!@<omx))#B)Ds_jJc!Z$|dG&Be3$*?oT5q{h9FHgSCY!STlV?Z){$TfFJ;%5VPj-4b6~Ub=cb>Ytb3;h*nV;6c9oD}NMVi@(X^"
    b"E>ADlr<dywX8WI)P~Z>wp`-HFQF-a896CCM_*|Nf(tMDXV-MxnLwV_;Y|<@A_-79i{@H_sfA%2ZpFK$UXActo*~5P>I$V`@QQk%6"
    b"DXM$-b??6J-PgVQM|AOnvU66=k4tt9{pT5mOIzz}SZcQZIS1+f{1WY1Z6}}gPrV(2=d*gtpOb&N+O`P6&xW)$q}S*B*>?Qh332%I"
    b"o1^~c(@{URy}a~Kcl^})f=mB-^R54!eX&1hUu=qZ0P@c-4$z;o!}2Z8XK^`*k1ougAC_)BH2gU=<byx(EzSq=OE>9!eL6qStLgOT"
    b"Hl5P`decUF5vQ{_AH=&w^|RsgfzGDQpI1|2wLDkQEskgL-hF=UKA*eK=k9+**Z<T1`>+4$zy0rj`wCyzSNIf!ukuq6pI1b?B0dG>"
    b"DG1l6q<zH?N#3q0&u+?gNqt^Yw@cddaoh88+q08)=p;NIw{0&F_MwXh$>Zi>8?3O8O(<JOV;kfBL+xK`|1$Y`O$rCe<Dt`bFG)Vf"
    b"%zyS2Jzp(t51F=yO#A$iXzOX~JZ+t)t@E^Zp7zf7amrgy`xKUF>uGz;?enH>?x%h7n`rB)Z$0&`r@r?zo<GaiCfPnz-o_+vFOusf"
    b"*%oBk?p3xqSWlAY+TZ73-REH4=V0AtT-|3}-Dh0gXI$N8T-|0|-Dh0gXPk+)&bI-t`MEUfHZAKu;p(mwxAAS;muu}Hd8*EB0=8{#"
    b"_3I#c^fR`5jZJTlcKFqEWXG<$$F94_wo1mnO2+mk;kr(ur$WE>o#EQm{+0Ht(&?(_b0OPyjH~WHt%sks{ibdIWjp?I-vRd*4cnXz"
    b"yG{tZQV6;4qHz*!PqyomuqzZq&(|#B(AmC+m;Kw7c=+Z1J<Gn2mwhlwJBhYi9==K02dIqwmxnQ{`<T^zB1`oA<vz5#Y7Ph891fZ|"
    b")P1;j?Hms3IqaG@?5Z~$bZ^+zYS{H^*cGdb_RgL!6|e0E@v6J1okUN2?XVPG_PA%*J}9EiX52q$jQcNRIEglMGaNcQ*r2-+8sqVo"
    b"+e^i?_m=kF(xJEg6U4m#G9Q1rebBgny|{n9*iWMEp8asoeTBxff0nd=&~zPtxsBw$YU93Y<6+gteTBw-g~r1Qjr+bI`{B|0{%C!F"
    b"w0?NB9uB?jkK0erc9?B_pKbjxwff0h*e&|JoAmi$(@Xa3t?oaqho9Darv8`zE~oy#{>#7qZ~y0i{%`*W{`UVAJ|$_B<b&iPDBC6F"
    b"c}ZQD{P+L*pZ?pw{_X4IKjP2-NI(B0^B@2Bzx?n2`CtAEQ}*Y7rTFn*{pWw>^7FsS$M5RL@7hOOuRs6GEVPgR{Jcl>F})w4eEetc"
    b"?c)(@(X0HA|Lec}XM3&7##wXbhb$1Kkfy00(uSWux1Faj@51!ePr~&1`~KCp+mElY$=C_5UF!clrP0F{Kc&%L%2Zi0-z|QK?f0>6"
    b"7cc4Q+Vt_Z-_rgewQVY<tzX-NOkqEJSkgxi_D|V+n9_KVZv9T_&wlv=UnM?z_?Dip{g?_%{CT@?X+KKS<9_xj(xGRG(<aVerR>i<"
    b"rTHLDFVcRL9&filbNMQHe+o&ro=y6kSKrcjke++kA7b#&v*Ud6&nC68Nw3m)kjCS+>3HpPh;!th?QWTWHfj0FWtY~k{2a8*0_*KD"
    b"HJ9}9>AuCWe9CPt^uBfC(yfyv{uugi@w0E6w7u@VEb*fkn_SwH^FjJ@@!^*FYlP?W$pp_v+6Hh*^ZD9S7u$oFt<}rc^OENCwe=w0"
    b"-^H9B**Ezh-3Ij*$ImZmj?Kt>Cxw5ur>^|7NgMxc(!oDZX}bs|eJ-ITjmK-#i}cY$ARx8fP11OjrWfhwIJC$=Tfgb6l^1Dxk;bF+"
    b"^IJ6iv-Ml~XOlJ$(|t<K@a|7_R<tDxS;!}GdJ})lAlEx-@B9|WvpAo{{UlE3tJB-nk0)e6V%VPW7RQtLdCyz?c~7QSI`qB7@g#os"
    b"P4qFPt&=I<t{$w`{c0D-vp7AT<Q9MSt$1b}TjxvucKvf$2!e*#4*j@%@5i1y#l!V3->*kyrNi|u-><g?v>B$z?Jve(<nbZ5J~lJ*"
    b"r~G{V{ya<m95<#}KJ>rjuh-XO!+zr>e|BUuD)hsRmpr~*Uylv@jhFm+V`k!Yxbc$5qx`e~iVYP;crN}b6KXu4|A#oA#r-5sZ{p`Y"
    b"?GgKPEPsgOS)5Pe=X<jMYEO$N@ypfE2fxLS2WOKQd*@U9?EDsgb}pST+V=Y2@_3X#yZ@Fy`?q25@zDR0#}|1%%G0a-d0$ha*LCRM"
    b"<$FI%{_Mxr>$ncjZ-1Ln_){K_^8LQ{1;=T8mOLKiTR-fln_>4Y-><j7&A6+AdqRJg@BJ+KW8AVWl6DxkDc`TRd)C8vPWg7<Vtu!?"
    b"Uq9vh^>$@HUBBe<DBt_BZ_>h{pCyk+`LUmVo%`w6%k}N$`onr8z)(-uyL=meocr1j*DrbA<(r}VEl)4k@ApN!o$l-My`Lq2_G5qT"
    b"^u9~}?8ju|uwJJ8;RDiO4>?XR?DG9Vm;9l&h4Ho1omtuCRleU~yu87fZ}1o)5W;rQG`BqO@?Ou^pEM$fL_e&6Dc_zS`AFyMM><{~"
    b"uk-cD_v=}Chw;4S@hIQ>v3vG>mXCubnDYJlY|nYRe#zre{?^au_if9j`s}8iO{#V_soJ-Z^djzO@y8VZAy1E+o=mNFHnrN>)cPUr"
    b"CviGoy*=X5GHYkctes7*b~d%z+0<$;rdE3~wLY$|$A;&9&o-FL;}s7#KG|mN#Wwr6z8)L)2U<p0c#+2!c|XeE`rlvpWVE#xqpiId"
    b"ZSBQq`ze3k_hihq7h|ry7;``6kN%HFUVAa-e#+yEydUM;^Bj%B_F@#a7vt|k{+K{V>+h%h@t{ZR??YaX4cmww&BFF#=Cv1duDzIZ"
    b"Kjr->KljsK`Z+B5qnY<1ug8YHqm%vDUhKbb`LUnPF8q)`ALwKNe#oCcI9Yn%^8FK^EWP$((6twXuDuy_?Zu$`mhT;%488VZ(6txC"
    b"?OVR}e>B{F%HvUf?B}FKZ+Se*_kK=>VS6zQf6AW&eOrv-MIMjx(+%8`3@`F{l<)nVEX?*|Nw(XP+^;`bnC-=qY%i8%d$A<ji^bSY"
    b"R`mDT&-jX<`Wv?ZdDP!7Px{;CS%15{=<mT@xD*VI>DPvMZb)yx_#C^BhW^<Qll7kJe)H9k-W&2;!*-9Tzr#I}{tgXUe}{(l74t6*"
    b"={Z*44f(BMd)%(S!##%n_J-_#hlZfPLqpWxp&{w-&`|XEXb4}XJ2&+ymdq(y&K$qu!7ir3G;u8B(7;Nn`P5MKcW9{kJ2cp!Z#L3L"
    b"Lp(R6w_iLyEDiSkHdpsY!|N{|Q-KB>l6D%ayCI$%_Iot`PD3&qUVpJam6>#Lvjf#&AF7S_hO|BI-LT!f>F>~0*WaTde%Z`PsJIvT"
    b"<JJ)}LrQJ$=a!$Ze>~|AdH<B-s>IFG`Oy&H8q#}1ertH#oCTJ4`r6Nicy8G4@!jye2OH47^nW(QbHjd*yJ5S>anp*@&S~3?KN{k>"
    b"VZZs^@Vq%1`t$`?Lwsx4?_q{`?5DAs4X?l0p9-E>I(D@h;<;hJhuMzl8i%g#hInq+yTUQwH<a&&ZT&?Yt9<%`v*Gm@`;ZW8+BdE5"
    b"hC^4YVS5jIxp*3qyCI$%Uc1^K7jr$G7U$g%&kgClA-^?jH%DKcKGbYDbY;SHT7$FU^%sYm!?!$r^VtyJ8q#}1d~4WlUi5dkIqReU"
    b"))3DPhc{mh+s$q6rjst24Ttww4f(BMyNBI4otDAf5YG+iy&=CfY&W-=o{y7yHN<m6dT)5#JP~zFhsC)XwyqMJSB$4$ctd<^Nbe2X"
    b"J#09xa=OQAc=<(oZ^&;A{n?Q9cer`g-=V>#Pl&%Y#B)P>`^DjLyZ-ijm<5+YI5i~w9U8L!4h{B#q5swp&kgDA7wP>M&le0$e}|h7"
    b"{p}49a^iJrupx={@Klhr;%P`AC&kl{K$nWAnFyaOo*oy1+s2f$?_kzP$-CIp+pa<F5n12+;!hq=-@T6ShV<T$-x~U}VaSg-+`}8T"
    b"dtk-HdU#xUPN(<&ZiwfG?Qy>w`m@14YptiQykURbyW!MTzh1iP*Xb8Ww<@`d6b_&EWlp8{sgrWo-=SgXZ*M4<{tgX6e}{&sze59K"
    b"^-Dv1Ye>&Q{BG#ahN8d2J?taZUmN1NA-(+~z5il+DqG{nPdgh9U9E=v*09~fK5aREL2rm}4e7lhzBN2=j_+|=wW-=HY5lz+zBTMO"
    b"zZ<rj``_UnS$~HH1~I)i#J7gSQ>}*l*04Qp*WcmhLw|b%p{#ZqU4XZCT7zh~c3Nua+>=61#JJjNeGmd_r>6pu=%<?leD~AMyZ^0*"
    b"|L1@GAOA_IY3cJnWBmEwFn&M(``Mn#&;K4@`Fi~K`26pX>r>Dkf)byC{8NCLR33u(6x6o;<l{wckN<oSMRY#zgM$BfdSw!R2*Ohk"
    b"ACH2dJ_M~l1mW5w_46x{O*I~pSU)>1c-9Yz*~dR6=Kj@>cf_w94?zx3L3#)t9|RcT`WWw&9`gV}dI;LbXEw*}abpu~SLBD_^D|R1"
    b"sXPV!DHspIcnZQ}&@y1?Q&K;#DbI&3kNHInrt2Z-PeHhzk{CZ<xjsj!JqM-FROcUp&p|PJ^m8qUtMxIEIewM;5X2T9lJuzyvh2_g"
    b"iP_8LAxJeoB`s}|&u&Pl_!yYnzCM+NSx=vHQdEuhl=SD1!niic$2DeseZB&MkI7(W*ymVbn}v^VZS$<<DHsnyxHd_C{wRFj$&9c^"
    b"zv=O<5wxe^V?|JgBs~S~AxNKd+03l|d7Jw6IkedE>0`dw7CN4S__=u?DVwCXr(|r`d@f;j?36aiXFu`r3N1dL&y0uk5R9iFd~OhJ"
    b"o8PwGKYpZaq7O-V-kJISl%%UXC68|EHlFQkJO$x%zmlXsC66!Ho*N4$@Z;wFd8@uX@pz873Hn1Y>O&C1^OEP#Ao&<_5gyw^l0M%F"
    b"BID<lHN;H#ko4!>B^gi2r)n}u{8T)WeD<@wg(T@AiJzLC=-=m_Dao_v^tlo}&F<PohpW;q%A4p@!ANwt<L8QW&gb?JF+I8u&k^^e"
    b"zxou#_UMZ`6J-;%^b~Cmk)B_|MQs=LT{Je)*nSwVxQSBTM0NjR3%ls?!@PgTyg$9Tahs@zU9|tOKYm#DJC^+mm3?r^Q>`FM>G3)0"
    b"{vGT7LUr$+{U$y|@p{~`?K8UVef9m0eSdmo*nWz}-q$!@)%qrS3^X3gW7Vpd%I7<Vw5?i#S&xwj`<x)6^_bBh%8!YO2b3N^WS}3<"
    b")wXvOGq~)cx{E%$hw}Sa+Y*Ic6n9a2ic)_3u<dtj+v-5n@-Etc*tQ?0hnq>f@7X<~v5B59)HhWtQG1HwV`9qkt-EM!qQ`g<XncG$"
    b"iN+@S^jlmMchT1UQ{PMU`9cIW>n?geDxA#v6vaoJpzK?KMExmxxcSaXuA8VIM2{cl{fBv*(Gs;ybm(jBKOB#D+*g{Y%3%{dyDv{y"
    b"2T=^0DAh+_`w~U;?7qS({uH%sl1o%KQQt))?4qsvhaVu0^kX5HeGNI2`YB4~(bw32IQB;sX?hoJKYX|e5<TW>-4~xY*4Hk|o2c)7"
    b"J)W!XRvLli$LGN5d@LC8n6F(FchPu?o)(O_$=6f#w3!e+uS%P_B7SmxinhKmw(=%wk4I%amZ#`xPayi#UsUjnpMDP&JYxvED1M6C"
    b"S(Kil^ch);W{7OvkNt<^8Ln~B*hHUOCWSv^$eZYMVoKB=an9?xHM!^!FAe)u;ki+`sBfarDHjD8w@vgIFCwzfhlo$t*+q31^{41z"
    b"!n!E$qPB_ZepTJOZ;!!A`{1Ofr-&$px``eWfEaS#MClpPE>DA!s;1jR)aUk#=sCX-J;$r=gR>cKE_ysf+rLnI29P9rM8y$}YZrxG"
    b"wBK<&1_%3VY@+8w^t~@cc^4gi*q)+vU7P4R?};8<o9OvmV}GIXjN7=V?xN2-rfZvpNo;~m^tme_dd^iut?i=E)ltJ!le?&HqR+j<"
    b"MPV1kU6gjwcE`t79<^JgUG(|dozQ04MRgaoUGzB;J#3R4(PMrA8Ro|i<2Et7SW25H>{o@di`p*Q`zm{1_0d<_yNA6PchP>;W8O>D"
    b"H&NO9Ds>k<UMTMmk@tr{G&WJ*fB3+}$a=|r6O{)phE0BLBAetU`{%!fzuCV9D*pVRHNh{vx>>9(o3ZQ*Kc%l>{(SG%HZAE8DEq0K"
    b")=8tMUImGYup9D~&BGl@c&&m%ZP@?Q^Hs9+1IbL;elhF@wG=%g1*2+-xtfLBJ-|xws#sIG+GUz7R;`r)OYyq8&4#NFX`qn9S84Vf"
    b"tzTD_b%EO&bGdBWDz!D$*Cj18XM5mi_q??FmE+n=t=VoovdkCd{Ml8dx0pv#Y=ty88w-2=lDj^&G9FDi=y#=RM3j_PgWY@Bzl+8)"
    b"dZen1+Pgic%uXyZGgV8szD$vG(-=_T!PaaU_SBl??CSX%_Wg?)+n4rHlC7%!ESMfoT|f}*``i+5-?O8D%5!RVn`*tw08<WAu(>=M"
    b"UsX?rXMc6;+pLMfb0ZWUV_(^xw6r9BNE(aDO6nsq=z7&g`ct;|wjHvME>ZsKJ?3s2xx1^WqyU>S*RWf7*bP!+ZRV~t21R-e)>OH|"
    b"RWFlv?fQ`O>~}TtQdg9RCC+snBd3<_{e#QEpzMC7Ri0U*VqdxS)<<D}Au1STOh9}7Dti~giP?PP%I&(Od0>LHa1~~JYTA0>f0PjH"
    b"aq}?mKT8BSVK3e7qN?3U42yW#KQ<S9&w^J`ty?~mjgW?0v<e%l%vT=O7aHjaHW=0BVUO+^C$b-GbaJ(|(b9Z4!u2-K>}kxD8Co#;"
    b"y1sI<PtsaWv1lb^8}Qt0*Dbb0>{Ii6nPe54(EYNf8C6l!42dDz2fldOYe>gs@*Zu1)uvDA*VV6<$JJ7?PuqiEX3NM%#0Ji$W_JKB"
    b"%lIqyw)PRbf5Z$OeFXc+rZA&Bz!^k5H(Mil*n}Ap^{>t(G&{uBDx;h!KzrGkn$~E=H|lJvtJ=$>3PP6sn>}1*Z)LN>Mv!l9Q{&6#"
    b"LbnfGdM&z)_zUZ;*>bSKYLbyQWee!KnmOHi*V0&S_O5lrk~}hETI#FVgI=bQs(lof5fQOb$~N)!xXhDeimRA2WeY$rUj;V>8~NOw"
    b"29e<bUG`lI%B;w4$tas<Ys!?5=?JO$OqPa?n&~~81#%>Ew=u7#jan@>rKBBg0KYm~)Lcm$Hto(Cdg)c#u$dhEA}XxZ^*`NGB_Ek1"
    b"rdVvw@$Q9hYR1)N{~ET;d4mFH(I$hb{d%F)C9C^&*?y~8WM8#b8O)_pZMfKc9g(RinZ4G>vlXcR%p==EZ1rd{)$4Il4Os8N#!3Gm"
    b"i3$*Zyi>L3DxaH}HP~a>C$Zh5_a@y?JASzBU&R)kO|m3ed44EUB>-_3lg5^%KUl|m?!|T((^N^C*WQ)fDpOGQ?S@T@AYuNpr|-6<"
    b"6!TXY-KI+Dk4@Irz}I|DmV#erFK=q3&yOz|?yG4+>#>#jOXxb)-ldr~b9LNIH=2%R71%-_QgKbisCycPSGlChZI9f(Uu(m(++dgO"
    b"wt8iw+BWoMec6MVwi-!uu*0N&zC|a2)D*<9S?Ipfh>)CZA{HiW(+V8&%50`~Q&mG@!a=3wVvl8GI`qR}E89lSzRnoMmbGk46E-qb"
    b"P1%^Lxirc7(f%YR6>9es+HE!=i_R39J$9f`Msg6ivh}LEA2y(T7PD!hV=X}$zT3q~poi`J0ed1#pR?3#LmKw#Y@gB~LCkd1$2M%X"
    b"nUCUz4VI0qI@6(74b#|xD`RGZDVysmG9Lq^=$e>vY&gj~B&cbhI@okA!!aV(t*r{XzjdeiZ;P0yfL&oL;9^5@>j{N!R+!mAw(Cc~"
    b"(tKEZVQY(;0GA6{>P2eFlx%PrzM+kbscJKH^no%5=b5fBkuAS=O(9C%3>mDFIxjSBoqzuCKVq8xEn%4kN(xug_x6C7Uk<8nLsA)E"
    b"k2aGiV5`<<o9(K#xOHXswq-SJ$cvVwXmX}V8<HTkf_;(9w6Z<TY&-3{wt_M<Y@{Mj8jH!4gxN-B-ga$=@*^%jfXy4ZFtQ76U##|~"
    b"ZCb!KhlAa%*bbtZuE1z>McCZLyv#nZuhK5|LbpV1_LXM((<WJQn-ILrM%5Mq3emr_v_UCs`sR-<TRO00Dm%~6#;B^erV|pQ-?NLL"
    b"N7{~OW^{GZpv@0^W!s(Ye@z=%V6mAJu)VZ&_uH|p?b*zjw|#wRfIaYf6|8<69`z1e2+d<FirFS>o2WG3zq%%;=Etz*Y(_%#kQS9;"
    b">}^t!z7S82x)(NmOR~)*xo#r~!L)+SEz@r@HYjRgH`a#PO1h>=ov|TI;Y>qH!A+ZJHg@(HE>iN0&42tFnWNNsu!re3R;JYD!@%z6"
    b">)EVtSmP3PDqYwtv`wtLp2up%doe@7%o{mG6naj4Et?{4K470RNcL^aDM-_RED?XnoT2P~6!w{Y6!T!R^EO1-wVwr>5I%{LO|)VU"
    b"WedoDCOv@hXe-Q2ZA^3j8H0dVVk@b+)j5<2ZkB8;a}P*Vbh4fjzmhLwMkIEwEtsp*-!wQeW=tR1{!q%aH_gs8+qJT3UDMo*sGxe8"
    b"(dVnirnVU{wr*Opr5gN~ri42m)f@v;zOwqj(`}}i;U_yKKm;|-$r8BM0yJCE49{#z*B(*hkZn!aqneRw;~B1HkMbGp(e!gYSik`?"
    b"V>jVA%Eiun9otqqMtat2%HrIb=9AWS`&6rm`ChOO)E6b4?d@tAIAgNV@O{nOGTmfmltU<4mBGzIGmF}`KD{@29Gzhpxw*ya^^?NL"
    b"_Hs2$L$ug~*mSbVIxniS!_9NRF_rU^tNgcW4m8VC!&8}CovlVbz_d)8y^eX=HpRy@O)>q=ZVVnCz~Z#c-V6-;X0F4rE*lny&9%Oa"
    b"OG1U&RJB=HT`pwN{%FpYO@!(LSfCX!e5O9^uFI0NVW{i~&7JHL1#GdJ*kyQj`&>37%nGq58M1TCtbIz#E@1<(58t(IMu}j4v6GrE"
    b"ch?`=(~L^<^W3y$!I}MIZ*S{PmP~<nkE?3BLH|9-lebxJv){gp+ooWB=8l_g4E|Z_CDx&hZDgI6X^P@%naZ<orw6L2-dH{?Q8=--"
    b"vTS(q<z+dR>+x=wrZ(4YhT258ee<?MP3cBdK91_NLoqqWg-g}1Fzrw#w#`vn)Y5B}b#Lx(H~Z11hZ~7!Gqj*ZY;-VM^KFJ=HeyYh"
    b"mX$1>ew*Y;*vs2il(Z2vjsw9_#8Y=Ky5W7B%UTH0WUb;>gdUh3ZAN8p`Y4T$YesuFtq@yvgV+ohJRl-CHs)C(<(Jq?*=Sjxei>(w"
    b"n1;1)I4$lb<jItmeN?xj$+NIwx37LRk2^H@lx&X|8-ktzY9voNcp=@64c;EjZe=P|X7w<anCWa5zxAM3#9THlV^*+z&hGI$+lEl|"
    b"wso6wyganjqv{AS56x-qnhHI0U<F(CWfp?gqb(+o6ze~^quX(6v+Tv>ypdjT#7w;w(^O)icZ|J(A7k353&834pqG7J(@<u3YHKkI"
    b"$lMNFf5}X7Cn1eXSuKrC(!2s$LqoNcY}T5iVY{O|r9oWKUVX4t+Q*f(Z+39y9qnJX<uJ`g_x;5lPVS>bDxlX1Z{_4RJeDZRt2AOa"
    b"Zflrgv9)UEll{;vkl{kIEKTQkQ!~*cV<sav*Y<hyPi%qvb&;Tp%?&e5=Gr$|+pkM$?~h!2c5~a>y4xmiP6qqbCd?;cIk_Vk%K<;j"
    b"rjKt-a!1VeH+#-Z<~~hmv%tPEer@HLtCs!OLrK)8lx!Qd<>U^EsU?DgHl1vO)+HoeqvD8|W#LF#(BT)ovHjU#gyc46l3|fGM3=sO"
    b"5NpOv7tBr~zU_8|GA<$!-hNFBmFOn^Z^eff$`(|t4J(hBZ+FgtDFlpJQ$eP8ujZRR9{16UiksRC%3`+7Hrlouikq)&^0vTCx7hsi"
    b"X{7{Vb3APFn7^5)0~WrB6R_@mAPFzpdRqTXmyEMV>V=gqf6s+-$%1JBn^~7%h)rjvx*1jGkypPhK}UPwTs-C$RF`953OBZl;nsDA"
    b"<88Xh)Uqw6DI=IP2p`33{?yF!!m1^L)!e(&4pLAE<{#wc@tJjMW<=s&F014nCxTiL3))S3n;#i{g_)ncKl^M2liJo@^Pp2u8f-8d"
    b"&1RkXf%8Jj<791JHevl$3FDY*%4QeY2lo3?<Aq>SMS}<b>7aPOZH@%<-5535W>v@~wb^S1vQ3rhqnAZ{uz@qxY<5|4KLnD)u+?mz"
    b"+F4|Q2&3%<HXknA?A%?^O14Ll?s0#GaH6R!tZ<?~?(`B)OlUE4Y^GP1v$F9Us=`*HKc4Lyrci8&m<j0XHB;xqym?bIAvzrZeYgD-"
    b"lg2J-7<|OyC3A@E^E$L6CZc`u;M5^J+ULOAXq#(fyM&+w_tLA>bnB)*`a}rK=Q4XZ+B8tizPWoQbN<JG%FQmg*;-aM8rE!%i@)F("
    b"fIw<^Ha^gpQ23#YqWjMRaU%-N7F%*B8#C4(L^pCD+m@o4;TO?T1%hn<GX-L<7ZDBp3ig+o{5AuETu|ZB1$Wa-ZFh#)PHb1g<}+(%"
    b"LQjDZHGzTZ0qBCwVq+8V-hHqAGCw&teYWndI-vwpDmWOvtpZSAOeu46s(bG}vMUg_pBo{>Gh&<e$-6HVb6srj&1|h6o)2<0vCVC-"
    b"oRJ#^(`|ERSyy*tBL}_(;zG7=^lozAGm4$%?btj(SiA`J6GHH4Qx#H!A!5dUT^_!z8Z-F@(82WZnFUuu{mr${!&h9RUR_0aJv+OT"
    b"bmUw`II@ZGwyjm&P;QDnLb3;)s905jsfzwLRia4`R%8=k*rv{AmZsNlKDXHsm+7=L;WQg$dvcou)1&X4JYoj3S*Cfa0rDCWMx6OD"
    b"9xtZ!BO2A5tZviJU3#)HP&0hmupECZT!P5W7f%$I+N>+Q6(?s=0n4lm0tPlfW4ZJfR-V~HeR|@7q(AVgW;U#}u?nKa1`2`JNz<n{"
    b"BN0;|gC9+&J_^t@r=`mLOH>*qzQmlEKoN5ZBbaqo%I%ArBBl4HuPFG(j5sjApooF|Zfse5ekW^X<vQ4FM&T%Zy4}_ZQwuCiSy*zr"
    b"2RBEvI`i5##V;&D+aMxHqeR44Oy>@}spGSF<Mtqd$Ve#@sj$JxxNoM=Fm;#z98nCWQ}UITvy3G`q|`AwB8f!OZQ`(NE@X(Pn$4Cr"
    b"RasUsM*v*2+h?FR17l*EqtzXIGOcaO-ZnU9T$?_&sVUnOZKccq!^bug72DW$)dlw0ykbXav3N+L=!_B2YqMOY?@#)@Efib*07YT?"
    b"*rq**B-rZk5hSP0)CHzl)auXFF^tGC>aXczWB1#8n5Cxu8c-*&E<3J;cTORYPNdtkhKE?l0Md|ip;TRgCuqx%5D1R`bi{3AAUt8K"
    b"HZ4EgW`rq%7M<shA0F8=%oXi2!p%G}cc&0T8g4C_d-O$6&m3o)GJcKi9X7pW0=fH4oF3c3>~;_2mL#0l)?|v#_bO-*>vOQEU4nyW"
    b"AEA2eQWCIyTh9$et|u%a)Z1h!#A~NBZ~mZJ4p{KZmp3~UdpBLz?ar4}KnXk{r%(YAz0`=}>0VtsU>z)5>2-S@un-&CiWMlyzyvIW"
    b"aeNS~(qC-%us_><1o{wxvL_54;z9!8tPtvOH_yh+><F{2%)uYpfGcl7NCw1F>lG*p3<sU%uDHB?AQ$s|>`i2;xwkK86ph-xy?xBc"
    b"A$LDcZ$E%GnjVk7|JZc>V$zth4DMCF`1)ot;?kSRWZzvrqA3~scBUp3Ot@q&v~+NNT9z8RfaNdWEt~RfO~07pF%wFQ$Q<=ATNjmp"
    b"uFbaP?c3C}&u%K^@{eZo@C)z)E4AB3uK0v4Hq%LF?p)0c^=1QCaJ<cuGi~HfdjR~fd1NM(B4|ySlSHj;Kt0d_^T}>z3&hr>|E%M;"
    b"6&!mraf`e5&GrOb>Ta&1eka4uHi?31)0)dnu>!eXrecRCw@sj@sIylIpmIpdWh_ctd*(N^X*=3H{=$d>Aqf*fz_>DnR_uAM>_8g}"
    b"mC&x)E?L^Ki%4nCiI7kc5IY6T%uWODmw_o6O4Meo^<)mOL{9QI-38w3*<)RCG@Dg6`OGZP#3p=zV$FOETM;fZkGf~(ttkd+Kf(v>"
    b"z;@>@MvG+B&;W<F>4@`<j8A|=nJ$^98jxPZ`Z1FYdne1fa`4r$I1kI%>c?>a6ScXb88im)f`?%23r@FLX>`5g?m$?%e)rlBQq$7x"
    b"%{FTa2A)R(sC;4DCHpwDx-MrtumxwBOm+Rdel?b`O?KNs+-uhs4=`biA~+$B@FdF6=8A11)5OL>FIm1!$L`Uubx@}5q}Xfu_V1m@"
    b"8=^i~E{;_aQnjI#6?9FniTY9Y;81Xg5_^}#D-s|He3aoHrs~t%cM;RdbZc<0-8Rxr%-_6(>VzqrcKN<coE9f3i!*}*fgEB8)8_{d"
    b"WjkQ+#^y-3dryGEcF%;Z<+kia%ovQxr^2_(|Ec=|b;C@%G(gE4va&6!LcK9J^IAT-J-96?Gihygc(g&qI@z@dfn3wC#u~PDZQ~l#"
    b"H4S7+ZV}KmZ_KG=a@<kqcH2Sd(S2<yg|n=#GSOm+?AYFo0=C&bF<5GpWMJOR9_k*stz{f#01Nkvv6|V<t#>zc@w89@rh^C2o{Q{v"
    b"wsYF<9cK7OJR=+>bg4(*f(p1)Y$n$2d{|VSXnHo!^ELf=xW>&aInybgIU8hqCbOThAsum%GfprLaPpeYpz7l_l&yU(N2)VKH!uyn"
    b"h%p=orea-fYy>t{7l^D%_VyGPj`EZh9tB+#QML<1wztiJ-QWg`ZEPFyPV)x+uAnXi0L=Q%)91;;;VY~ye3-G^eH%Y)@0w;*z&v}i"
    b"0wKS_obc{Q12Gk2Hl=BeiAUSVv0bzRgyGA11i*G2`yi+p_8kuakj6k9l}LuqIrumOr_^>+XVeBPJk#@FIpzZSCoAmC$tE-#)^K03"
    b"s2Z3}8$vX03*q75ncEGcnNiK74Cp~ypy-DgW`Qt+OKCe>nNd`N0#AZWz?1=m8bD1>H(~aE;q_H4(i$d^i`R~lBOV+*@{l+j=!#g`"
    b"^A=<wB`i)N7JY>stQXsR3x>5v7}^B#F-`_tMu%9TNksckd*I<~y}MOKRNWbBff>=U@rVp{4={8hN35o?;tTfT?2?!um&X?f<PEft"
    b"0~b*h--+sB#aE9fMD|rE4opIa`nkL9R{^agixC10Dh4&_xDuG3%>o;iB26eV5f0uphI>C$>g^1{1!ZFf6!3*@`2@nm9#CiyQtd`5"
    b"do1drbVy_`v4!Rv4(}mU-qfG(B1-5f0iCp{F=lz1#x@7pIvisL9ZW5oLt;*C@aQLW2s1w-aNmq-5_BMTh02LDoGAVtYuxM_4-3HA"
    b"2?TpF@2<3h4s05Vx|A7Vfd0zzo3MXU-7K4u=4o6rbcY_lh?s^+Vaei*T;`O4O!^XF>w}TV&M;#Tpxwf)!*EdtGce6m89!eUNIHf="
    b"b;n163bTQ5U;E@%aKJV`HGq}}IEJ#5Z3N_$jz!+Z#43aXozZ&LFT#}O9Sz5o2|zFfZBSZu{(z#FEFoCAlTkqU6j-bKkCeyD1cT}v"
    b"uNi$HSZ~&7LAiz*ec*`)jAiLr1s|ZK_F5;Yi)gMr1YSPqO`l`|Y>)=+y3Ei6zI7GzE3L=_glU^A#f^<L<dsX&m&w;OJH_^1Q^sJU"
    b"*A3>I)-eY;0=nK&1?@NmirWJ7P5;{`x2N<V8Bv8oSO&t(q)CGD6ODojTs-HGr~>cYk`zRpR8m{w_S%asla(_>P`<n7Qb?f!_SFGP"
    b"dy!2sasu(jEM5b#VDZz<%?l16vWJ*YXfwhzkB2geG6dAP{df`&V9CQ91Qcz~jTMw1=`FbXN|-@jo?^;%g&EA|gCv5Tv7mgL)D=L!"
    b"55G!Tr1s#@fhJd!4a+7XyPIoBA^8dC%C5?NBKfxJ8qSG3#~FJXdKtl+?465ILl7;Ya3)LCoGpMYPrA^aR0$fJ>hjnTQ3o;1K`Uj0"
    b"6LqkWw5^N~Z(i_!5&#)zK$Tr<z$msCcWypG2ea~t`g$fS(7zc?4br?iNifpvCT8SnJ`*}f1k-JYEqZhIJ-AfW#%F~RMnzYf$+uVl"
    b"W=x21>ihyK@?Aux?K}IkvPvRa)-;%t7dl8XWX>dgXB+6F*A5u0E8NpB1Szp}03-DvBsU~@4%V+nFa{VxW=9_JW)0xgvNqd_DVRAd"
    b"YDe{ug6ZP{+o-$ij>@j$!Pv6UZ<44U33NAWJFsiNidpie@qMOMffq#E0r(ViplF!v0!<C}XEQ?W9fJF4l@dQc-?xgnmW#remq$rG"
    b"0%5xuf&b#scSRr~W{$SZ-Y2=hmbO^|wvpPa#T9}`goSLHYcjltAj|+)XuCPFLLrEV*6n8RxUbm6BDI;%Qi|@0V<g&^0SCUovQebM"
    b"_TYjGQ^bT(P=fv4R68V}KKTbIQLL3ZW{ASppJ};H6e+I|g>_`=yux71Gei-wa590|>G}h@nQdX#hHdMb(r^@%^k7pSQr9&}3T8`?"
    b"&4SD4)LZieAU|41)z-gyvx&=MhQRH?6P1O65;gtA#y$bi&|yYMg2j(fU}kEME}@=jaALen*2bB4mqN(HjEvxMj7w<|5q5v{rxdn9"
    b"5)MoP54jTV2<#>U7Dw}^;*2W$SF;W=Qgu_pXQba$SoC>@I{;Y&6fX~`_N)F-8O@mzgS-pi4t9P`-j2P>Yd7|=<|54cOuQ8Gwt^NQ"
    b"yKL&{b6fZx79kXGDlP^6TOknbnH4Im<3Nc?Z7wA$aB(iEeV5#JWG|C3$GC!AVb5IB%N^&Uu*R;iV$xlZHBgj!8$Ec41>ItsxP4bS"
    b"kzEM~Hd0~KiF5TL^r?y==G;J!xHKZy7reSW85<pvS&W`8W4<(rFc;R_$l8<#+-xG^qF~Cx8bQflQCS{NQ5z9vt$i+2!Dcg7iK3`k"
    b"nCzF^Z$q_-ZR*(iCf4EvZsm59Vq*g)B_QSpwwo;ml5$)INge|-43A3>Hd2y!m~+LWG$Sk38ZK%{o=Iji3mnsy8F^CbO0JIm3LcTO"
    b"TFrDJ8_aZ`X*{n$G^&pA%7k%;6G-jFSjjMQ@m9n>AwUI7xRMLiG|~eIihL;26pDPB0eRBw4RKAKN;br<sO-1|$R{C1r&?y*l<46`"
    b"lTqM-5OfAs^SBR2pRIm^WnMvt_zLk-Vh6<K9XNy>ms#z0Tkss`sAw5N00L@o5!;3o5#Wsz6l~A2?bg<z-THD{6T${|q&X7A87Dhl"
    b"e5=MBjSFJ7$q%IqGDY$dl^9o`QLt^expxPLDA@QCPxtNEWHwTwn35;tj^lfj%|<y@DV6CK!j0koA4#e*^)MDU#y(1c2NUMdG*c+1"
    b"Zf(T5QCtB!GZZV_)HXv8iqEB_gc)FhYsKe)u)Engb^0L}JO!>Yt2eqYh%Wh3D4)Q4@$_Y}YHaCb;sV&@)3=h3R0~~Be29tg)s_Be"
    b"TDwh3PT`{f$hSpwzjUD2+G~9fAwFCrYMJAZC-de4O6Z;sWPZU+LLgjw;kqQWx5w+qA%y*9hGeNTa}ob6%k;ts_s|>;nhl@5A7B5P"
    b"p+bxY(|fHcQty5u@v$q*DT&i7#Fs1VG7x628GOta4ghN1+=MuNOqHN94Ln#-P8cF8%zTaRxde)=D2M_KG9QH4N|)<IVp~{|NSsWl"
    b"`&aYsRety)Z-o>R7m>A^;dYz$oKG=?oZDg|<`|}oBnbQdX7^Ojx(hmd=^~Qbp(J}$Qzvc`&%A2;rY8mI^aypry<L@Ku!V|sou=nZ"
    b"PPHjK8_{ce?>aHh)}XmbuufKp^m)@Pi#m$io~{{5tw7_XW3WehXvy|wUkLV#D^2{LGzloe<#H&Qj8a=xL~?8+aDKmyxLh6h=gxZ}"
    b"=N$j?%EE*vl|T+Fg8&C%y7kKL9{8uQ=ltQQ=9taa0ef}ZBXH1|l3f8A=RNFmLGHkGw%P3WK)Esv&F-JnHI56)`Z7hfzVj85O*m7h"
    b"Sm~2U!O<-3QcA_-!Uv8fiAqGygdXa5y!g{ng>%mY9%M|kNt}XkV#bWvry;Iz@xyBZu>P_MQ}NFGH5pxm!%03JG5rV)E5%Kgut#cC"
    b"4jf0+{MS2)g2YUsnYLWR3c#XdDyeOK+BjlTiDfY`h2mskjr}_8w9X_M*Gj5}vX7D{MAc_ZL(~C$Nc+ZK@&*jo-U20I+m%l`xK)^r"
    b"Ea$16vgj+Z>dSaoRY6MAOu#xGd%;u3K*P#tc~Y|K_OLlpH24x4HxpFEsW%OUU0?>pjPF7zA{W5+q!}#c3`RiO-~lt2buA=JMw=)e"
    b"I|6_w83T6n?5#FM+4*|OKSBobK?lR&o*&S(5deuSnF-=#9b;v?<iHm3H-O+93IBq%IU7q!%VwGY$NBsa8y+sK^?>c-F|44RDI3LW"
    b"#^~UMnSRc2ZmNU);6q;|Y!0$zSF8&jSJn#2K6Op)e8KOLF*>~eq|h<;I?#i6#(8B8I|QxcTVL@y$eE0enfZt-iM2@{3Rp?@5Hs67"
    b">1zH33Os7t;x7?N{V6JGU?fxHA$VZAcI5<j<pfL8#NuLuVZ-yj@m!P@X|93~EZjHSIBZS932;_X0nBb}E_@XaHw&yM(WWSt<04ft"
    b"w}FVbAuf{rqGVc<-(A+foahNd`11I;wiA%8nYD?DN)9rTV#Zg!W9BOW5<L24!s5=5t!C4&9$f^KvS;gTJ1YiH_NnQs0!}q%Xnkx$"
    b"Qpw$?^Z;O*ua;W2I14d3d;kDYpB&H!h)fgUi_Rz@v5E|H60nEY5K#a=+N>~*YyOSzoRvf(l0E6L*`p~cKNOWWD_q|OPM22{BT#R8"
    b"QI7pJznPf0L~|#58sey_)6iy06&9`H-Ox_^Ov%H6DX^BE<)lD;hBn^CJf4Aia)w!o!;|!*BPw_(mq#%&EFm&e1267O6Ds^<(g^b?"
    b"&Q%~KucN6zYMl5-1}&hWDI15yiTMFgUtt2^Uy3&-CXgq*s=RU6r1lllb?T-0rWjIgBoL<`&{dR7KlAuZQxpQB&D~TCIJ46(vFWCz"
    b"rbIZHzO8%eeh8Cam$BxiK_i83dq#);5@)g>ArhX#-e|1C89_KoTr_AVAG$?MjLCwwMN8f`B{5b;CN?hoev!{zX?}?d0Sa4Z2;O`{"
    b"fD;%(GXxKA3#MOZEFX+BLJS<3Tb^22fsqOsV3cc^EI@1rAmZXx19TF&vXMKqxs~e|Q3Mnd2x(IOY!wdkGb*Up3d>*Gz&q=1^7|4%"
    b"$OV<^a(-V#bD4f-;W)EYxk&<1%mR>uN@zY4&$jjKSlKKogVmJXup|l}p&*J{S;q{+L$zXYM-QFo^tg<_$I{Xxz{e&|58Jai|1v3$"
    b"-0WB&Y|jTADqL)elhE%J*(bFR2sF{12}Eq3ynBTioaJ_rFV*GH))}k^eL}yoO*{AQQuYdFOt5z@v-Sg_53^Y>XGjo)w?##KJym^D"
    b"n@8kjvWB~Z;3Dyvg$Xe(xO40gcU$vS3(u*3<BP%-gpPfu&q-ldLZo;!Gb(Qr4wRhL<?kYUxd)YWDPAu~F?h^YXvUY5_T+j%JBhxR"
    b"W@Vx_5^d4bV$kKP+%9N^GjC1AGyB~Iv^dl0pzGE_Nr>TIDKU6*GpHG3o70#v_=p#1FHk+J2QZjOhFRv<r2h3UOis)K-$FA*+HK0="
    b"4>+??EMr>@WV?)+Hy5?g1PaaUGQmio`#Ja;Dk{j4qkKt^VWVm*34l;kot&p*r)^8dht;nljH$+!&F-K8J5h%Sh{h;LWfJ@VPH|#t"
    b"k<($ebRdn*i#33JkuZl3TxY18%vsy0N}lw&21gJhsLqTzQ_O>WOP~IVg~Qy+(Y^NyC5lLRXDY`T499CCmf&$@MOO%BWLEu*j)O~H"
    b"WRt32QSelHqfY7=6(Lxl_~A~b<6t<U<T&;#2XC;Elj7*Ky#kL8tSI^HC8i#2Q9~K=8xc1q_`znAuNh?zMEgx0dEv3j5e`AFgqIQV"
    b"xVudU?muSWJ%D_gwd!GOwsYd_LO`7jD2<k2K+I@8G&dnf&^8pUx1EoiMe?Q93G)m95q<6P`^G3_D(yI*!6}6o`F`k#dQ%FiT7q+K"
    b"UP_(;{Z43sne1>H@qAKtuc~157&D%q9H~i@p7%~Ev^@$RigcJep3hB5Wxs;Q^GQ)88=Z}?#~IH*q!c#DE6T&VycEAZ*cX*b?CaWt"
    b"cmyA}z?N=@a_<=!joph<Gq$9{1R#p<FJ0l{k!GBqXs+33*by`FkVGv&Jo_S-FMS2|30fC?J5TQ>s9$k8dQcwIjOkMmi%L5bu97Hy"
    b"DOd>4S2l~H@xp4TH#Gd7+6UOL63pRiF%3;kiZf?Ew&xm(e=3Ifa4s|Hhc=0a4B_mF7Hxbi`b9{5-k?+I-s=ev5mvy75PiYR$Itc3"
    b"tetA2gUt@Qr&sw9qrQ=VZad(#n25)d$T38s&TYoyvCg0<nPcv07(ygru(~;GY7tz&V{~@UEbkm0WP@eXm9V3(;;>b={02Aj@(?`{"
    b"XBiy?x`$h7SqI-yx{KV|xT5wI-aFM_@}z21VZ6{CgJ-1KT!I*3OM${siqTU}2rJ4Qa|%z%Pz0`m%RVUQ;K6;u<2I-^IXo=VAt~cY"
    b"U=`*WwpZpQwt?L*YYh*bV_=5M#is6?{{SB(`J6p9c{cXolc2fG-|b%Heq1WsLXtxXUVm}~5&oH0q)gOBrliIgl$jakCQov}2u*2{"
    b"`i7z;Y|6kx)lmR8_sZfTMJ{+SpJbJbWI>gPQsBPHf1_klb-LsLTeDjcBdzYo53nyhBaA(_RXk+=c^U8+u05H)ebz=Wg9nCa!igD^"
    b"s85c@R|B*#gQ?fae2Itth~Yrn&p7fk#?9VmgJ=sm&g{L56N}7R&!k#9{zw*^-9kBdjY2yvgPc!1)BbO6G~{J}0f05dPi8=xRBor#"
    b"69sffp%B?>WZc&=14<Y3hWc@ZrQ2t`-6lTuMr;_8*L_sHy(=adaKrs!@WKh$;9{lUWAIV=N~Xxeq{$Kpf$T%Au)I7OIP*3Yi3a6W"
    b"jD@ItQVwh*@pJyVe$@y+ki5MdCmoh_#6&GKYJkiXS|zYwFfIwYFNQ2prAU%;S;?;C98d`&E{^2oB=<r-5Gi}t&7`%tU^^hW5EJg8"
    b"I>-fK{1O^*2j%TOpf{vE=~F`o<CrEA*&xjyw;$X21O$l7-=@P9>7+SAQv>#RTy$NbyJn%Ag6%7Q&vw}$9`%`~iu+eony|3BmleJj"
    b"(<fH(8C|A>A~0o9*&ZOkQ?x0he7x!hr2$EPDT{%Sl|P}5R=~oQ(wiZ2Axl)LpeSOU(e+4`0g^T0vicGW(C7$N6Rh@1%!GsXhlYg%"
    b"a{<$Nrj6Pj?<P{DNXK$pInXCi@vux<Ar%^7L{VF;Ol-k)GMH}$mrXOFIEzYt;m?+-4<W665e_m_xO>IDpz`?`y;!;nzbI5XVe==W"
    b"+zT=W2d^%Yh9@<cLgEml0i?bDT<}8TBt|=%$7MxaC;;hRXAU$6L*fZTcAGR+cx0G*rca3ZOoDY2okn>+ecpqkhHMeSNVerZF$@f#"
    b"Kypo<Iio5x2?3Xcsu@<a@2W)N2pCaj-gX!4gd15V|B}i%q<q7*?hA6U6_dr_za|yJK@u%1rC54zqs-N&GLQanLj}($H~`7spN^DK"
    b"C^bdJS3Ek;fjzc&6ymru04WEZqyfmb6HkCQ$LzLwykZ0@NZynSIVL$KC{eH315+Ny&8I+t@Jd`2^1*duGaa@hh=Q*@%4K4`LOpCV"
    b"OcsM47$lThEsjn=o~IOBq8@=SQB|`x>jy76I9ML2U0uM3ZC^<1GD;sp35nNyG)x(Y&^9Jx%(sVj)<H~(_|%!xi6;S<oibT{7HI-c"
    b"H2;nX=2$=e7aksUHTxoKs@hql&ZvE}Hf1UuZJ(LEv^D`I(kn=p#u)Y4X)fItk>VmA<+{$igbTB0EHy~kPxk)^nXLP&i$KOuVJN?u"
    b"=G$Tx+g)*G$9$3^_!_)L1wwB+Kb$X!i(bqY`WL7n_8p(KF5JmRgg69#<V*!n*1YKFB}}}o%DxqyA}wyJO8I5MjWtYiDhgmw>c}?e"
    b"ng2>^*dW&!nv2ik*!=Ne|JwAKsk4F(p?{iEoZqJ@e;cphN;9};-&$#8=$$%oi`aCcjMx%shD0f}T(NoiVr#m0ogvLfyU^w?%fiP2"
    b"=`Jr;N{R?Dg6Zc$BHHYaVxN$e@FHC#zIgz813m}~K7)9Gr)-=2gw$YlnI$nWqWrF`_lAbeB0joI*m0^9W}T=tFdGOul;h}=J1MKF"
    b"2|CVYigXC6(=f_RBp}58`Minf6nj1D$r&&vE5xE;Vg}MdTvqoxw8I?$6L1`%`Yf5S$k73y(oBa?dex=R<(q<lLL@}A&0*@R`~$&$"
    b"9J{b8I7GR{QDD}@)5tteRH(GSTJpjGGe&^Tk}_8hM|Ind!;aeH1Q`hwfc-^GqO=e|HVJDoTYRic4LQ#2i=KL?Obv1=s9=}<<R#K="
    b"#WW`&i8$zj@x<Muj8K_r6bijlPcT#uB2gUbYoNoZ7~;JVSYr;tzKXLfAa6Cqy@<|I4TRR1oz!d?UKd?xoB~-y3fnB;2P+kSl{6&p"
    b"%rnWbH?Ns!0WU~FlXh2qfGcuAg`u{r<8DeVvmcUuG3R(@glcrH(Pu>l*=%Ii_Bacc5Km+4BrCQ}WDm>^)tZT(#T&E3*`QGG{KkUp"
    b"u$2itx`HGW7nBf5f|P4CAUnthW{h58;!kFUDa|K&b$0etc*|gUGl{1tNxxEFH!WBU@0T3cME$0^5IjnPHI>VB9E-wA7(s*j6EhYs"
    b"f|_z_JzEi^@C!OOyFr+sq4}$*O(JI9eT<?rWJn#HWuPe7rPNo<y$M`myOZZi%9QI|s$EgShup1MAw<O{Yyt~`nHgeLna6|ri|ph6"
    b"Q{S&u6l*NZjE$mG4{~C$9<(FUQ}V>ZB6YjSbuOL?4_k#Dos5JuF@AFn!C)%dZ$j&2;MyvHse_&Cuo_dakP<_f)1Q<I5!7@e3&#DJ"
    b"sxy9U-U1>{Y!D;TtQkP4RpdY+BlaHZ8|Q_-MYB+CUcx-B3w{Iki|9x%X$3`{%y6<V`z$llgdYwp2nwgU$ZPGXENz=$36*6bRVZlb"
    b"B9t+eujhP&BKz~b1?`0}Gj1?kFL4qkH2S3#NQHGb`l(_C`Lq{5_{PIIQHX-`!Xqh)kor5yXG|auP8$GNauN#!3seHZCVl>-gR`jb"
    b"Z428oZVD&I64O-~OvTqOFAaj@<|L=48v2kj3uWmPNfWn^OQIK-=%gmuz)=dzO$cR_b}D^#$X^r4Qxt~$>^OluW@8tMJ3%`Pu8t2n"
    b"rqhSNsLk6(bjA}1Yzm{iX4Jux?3J`aa`P(DiSLD_4<B%5O^SIC$=vbWI29FSTcrxaq7C`ZcTs39P0d`CWe5OC*$r2UY|51PvoUaN"
    b"4g2j%U^96E>zAsEk(Z6RGO;|8omKRvOhBGGw)T!qy4aTvHJRYqlI-B_bkh!+#BTMmX{rj26+^K}Nyy-{k909KUZRuQK^N84RjPLt"
    b"@@yT=7s>XOi1@-#wddlr^q}(8roSS_sE|C<JA68lY}#lO6s#1G?<nfF>VGm%10>Q}dSAFpg}0GbX-^2l7aO{Li9E}Hno7MO@tZqU"
    b"CnPwAEWBCDC+bw@OdUr8l3rwl6dT(d&7^H+F_wuO+HA$Hpz?EHb?nVTr2=X3p;AF$K4+U;YN3SoP?ail&SU^3l$k-ysmE2d(;t(v"
    b"Q!y<}kZdzNuj?+piTOg&x$krx{8QK(IZjZ}Yi~wq-}3{KuER!5g?0PvW98;h+0+bgKF7+<fl`BMNSUNn5T0yv?Am@qg=AWgk$-(B"
    b"=Uf!%sl)T4sT-^^VI7KDn!uoaWm4JF%!}c~a;Z)@cYbOCu%HtDx`-4L6%49SPx_A++0>b<WRqb!^a%?RA~*eOLqArfc=jJ$p5D?#"
    b"3V9|V<m4L_NFixr(8Ni(?h^zw6$69W%R6AXh_Q(?=IJ~51l9wEp=LExs2GE!pYB;6nc`aZFG4$BIt5=~C^2RfN1ii4a8>0zkIk1W"
    b"Jg+G#ke4Z(h+8k1P!)kGn>d_QB3p&pmUkHofJ2*{<R^3w)C)MYjZ6E%tjH<nc7WB+`WzUA4U}Pc1*)R7C{{jc62b*_u9@itRqEG|"
    b"D&{NX)9i_-;s!x1Bgmuw<^Y9EqO8|90f8rL#1xdrJD>y=MXQTrs*rz(co0l=Iztga4)t&Dj<9@)OHtMI@+=zJ$C)xEGmE=kZXE;9"
    b"DPmHgz+er5si~LXJX_SSTV0jn3`#f{Ug`vs#JcO`31)2p6;c){^0o?nbA#u@3?X&Q>vKYaCkf2fRd%eA&4tQ!s2O36s(y(l%zSiE"
    b"P$?-_>eHe%Xa5TqTQ&bBfM>`#1U-9_Q?;pS$_69UkK{0;nPMCObJr|@uP77)P-fXt>WdF5?hfA+gd-AeXU7gJEr@(tTo>%oHc>>_"
    b"&6Hi5g)Ay=t35oitKl`l02bj{!HcNH;f*R1wJpm`@ws1s#j0|aiTZ`BDrpv_x`WU-G#FI%*_<MHEBVGADIto{;GA)csUb8TykU4Q"
    b"5o!#qlv?R|Wfz&cFg<C8vDf@>5VknM!v?ST8LQ1n2o0Qp<a5tBViOz6g^m*i1QZ~NhH^4qbVF$51#J(Lz1?VJgsa-IBFD-)!q!t>"
    b"4HS%tMh0cXQFhF0=?RUbY+1)=^0Fr)jyZ9bbi#>7;;vq*agfG>BPo1vX}@t270E#azQ}#|)CVDyW<5~p)0Vk^lbIYu!dnfqJPNj*"
    b"*<MhdV!r`Oie3{GZMjZ>@`rM{0m?`J0F-8bl4laTpP&amnU$c9z2gN_h$LP(M<9sVf7mG%mXvAf*pEY&(qGh+@G`2PVWbtpM$;k_"
    b"h$*TI;Y*J|bR}Ovd&Yq&b%K~MQ_UM3GsOo#uHY2FGO5=>F)6B5;VF9p5yg`z&WKufjvXK-3r6qVTqkzr_nA%2=^1&VnlNUnfMn;&"
    b"lc1#JZ?mSxtS}>_Q%s_Z5PP4nCgpgr>w=%_0<M`L<B_oC2SR~sW>v@nwe)&2VlG^Sz{=&Pj&vQ(X){M=y5~A!4HA5yY^Eb%wxNE("
    b"gN3=`wNtyQQedlGG67_S>x|OMSp?lPWJqm_%oNBx?xl=tvO%er6WmiAOq8tZ7&SS42ZWSL#}_r~CmIS2Y-@)&VwICNU>sbHG%P%k"
    b"Yb8KEx{69>Xw;aSVM(E(0v7BB=IME|6Iq&7l@p3rxlL4*gP&T9+i^pw#Yy#BhL=_|ThSJ&LZcmELLlm;91@sERDP7mG$Q^cW#+m="
    b"xl$>_XjQ6DNGo^@#eH=`L7Ye{<rZP-MCX^;3j5;VEvo)GX4~b)GzuHoj^%kyu)RtBp%lnGdPDmsSd1#l&txSX-vi!5<?{)j22HuH"
    b"0)Ng05|Zml`9);33ESf06_3WvG=?jxtX%af`uT=@RlXdYqRfma7-HliPz~G1$R4dyz$sP1ITISDEHVWtFWzw0$Q1#sk=Rb*2LCNV"
    b"DmKLnpTUE%7f1A6Dk4u%#eb_9HNFm~>Uazk=oR0NYS=yXf8+cSTTVg6A10693lAke8$X`VviVOSG$bEh^Xw0BRtojvZC60!mH$MD"
    b"l0`GdLS8f5X%k)<7VxU*iWyDhA>74@l8(+GL2o7@F&D@ZBwXP13CCU|0drvBg$_giB3}{(k{2GEi2Y^iG1M95ykwX)+%O6zP7I%T"
    b"GnKYbN%IgNVXwAWf$XR_aAU8Hy8F$O@o(@|x!pO4yt%+vo4lL^0)y`cU&T0zRlLs|eANubdt614E@j|%ro=UqC&b8w6GRjghK36j"
    b"vF8{KkY4W)MzqZ?iZ{)Z>*Vnh)-@%E6B!rKY9Eb+z;w-XQ3SN2A1H-5!4iO0s4`g8c|9P|QzjlZbQqUM8WcCGA|TI_Af#g924sjE"
    b"6Sl(`!8%d(xppJ1_Oq(M!aN7Y0}B^<Qr{I<2rYDx{NgMDCZyFX4soW@weq;2a%A$dX7Y`5fI*6_vz5#ymK)0$TIn2SMb4hGru<*x"
    b"wB|=#H>`@;h~ApnOwfgGcc<nd$E~?YbUYP$UzL+UUu_o1-}M3+4!)`w#-&=h3sr^roH!d{mj4l|It0*mFZUr-m1;9OL7_}kdFXg*"
    b"+l4t^XTGdZ764v+z?v4UTKo;-!ehJQ;H3D@!ybZan!@&<=T*2Yk?ug@2kg<Z&{DYk)HJ$g<yO#A2!D`wVV`)YDO1s}kT5)hGi0}A"
    b"(hx|#o2Zb^WPq53O*+2OQetwzMRT5T2y##*Ar)o60o2lzbvnJ|ZveGX66hO1wUG>pea~kDK((>t)WGU%Ob9A@4&*}gYhDHsGqHWx"
    b"vYSYm3J_wXQYp)oI0!0fW~v^L`T|hdABWf3EDJ$3r7*;Aa9)=XR2Z`ak&>TLEd&+M0UB_an4K*rws%zCq^5wMLc(Snpf2G`#uMKI"
    b"=qW9zRObp59niO+QtC9NEJS(SP$}*})W^>YDy9A`5#c-;ML?x2U*bQjBy-d`<5?Ut)@xb#DO-Eh5d$UP_$g;fP>OG+!h)Ydgw=*P"
    b"hpsXtd>SRz^@X2uSX8F&Qk}JkRd0qNmX&m^bU`*HNW^iDFz~4?{u=K5K^0%&m>JgOybQ7kwcL2gw7^r9F^-TM$^<~k^j0M$j$2#U"
    b"X;8FCh-F#WX-B7CSWja?r<6{Je6BnbDu>DoR9vMQ2s9Z8HH9juyfM#ABFBic{)#z(X#u5>C16yT%Qx$*0iH%8kK{H@I*-}zVlYBj"
    b"pC}99Y0k<GD`{3!XCuRKjg+*g3p+)3c`e@?JKcU*RP`spZAtUQFL_3f%i7+*iltC>T1BoGaw?JmM;w(^fbYVG9XjiB6~{9Ju;4^g"
    b"DW>m2eHBV6Dt|`L!BY#Qd}USob;*&~9#_%)@afJwx=Jz>wc5*sh}pbIo?xSkt7N{;G_y}IO&j3Wz`+}r%7AzhW_$Kd5lK^(plapD"
    b"Unz${nTeS$Cj9k+PO5WG@{PZ8*j0rgc;y>^1&zX^_v{4WuZiO`p=z#l$e~m22n(!g^ie!{$TxK!H6cV+1*|AuR2Tf}M~qf{jIr=n"
    b"&MzTA)aNf@J;U`M6d(6n>i8R0u?~-DD;ZJ|kyh6t69Rjw(D_&yZ&^vdoQQDwAsvpQQt*tLz+Pg=GamtFBATr&6x9aRc4$D3aige-"
    b"^KB@6J8l$}OxdoZ2E#&8J>%leV*^E{@;wQdzBF|drRfk3Fq)WYP|i`-(YmvYKIO`YmCa*-99K2th61=V;mBt87fDdKE;F5!kY*Lv"
    b"wxwD8oN7W<2S!lG{#t0LPOeO2y>eGY@v6Gk6He6Wt5_|Z=X&Q5J_2BY7^BisFV4rC=%jMZN9KH-d0v|kQc9M?*PdyB_SULcOd!3q"
    b"g^((voJ5O0A=0L;9Y?s$95LdL#0|-=U%7$s@7S=|P0K`J0g{rAZyH{RMYt)|>qvr|lviL=TtSLf^qOzn6gDH2kBJtuJvD8U<Wx^6"
    b"71x4DFqmVwaZ^#7sa1X5X^W%-nc+pW!?PAMNBCh~#|d^;OtYj=ZJOJpPUO5)HD(PN#TZc2*GLP^g0VMLt+~z2G%D$u4}JN8$7J%@"
    b"<_Jb)z0YcKD0qcuXT2psv?N2dcBN@l5mkJA3?N!cqhrgov@qJAW9%4hoER+*k*fU8S_MT%3)>o+J}MzrDr_qAV*+gyM86;lLzJH<"
    b"F=VR8bAC+lv~Pf6&N;h8@@o^htr&%1mkwfc?pV^XRQ8R!NAte~W>NCOEr+JOR?0jP&iBeWUn<4{9^@*TTuNIMP~R8zLMM6zP$$z8"
    b"_aWe%e+hdcPn$sn4Jo%rF@d@&8ggs}XE}B+ASPFB09D`zw`=k>O#zYL%rsi3({S)Ox$tSF%@WyxLR7F+(n^)oan97ii?h6GpopUC"
    b"5w|jP!i%43MR}33bT4zcFkH%an5e4=y^*>qlUWf&6+qF|rBsK*;cx)js(zVNRUG%6GwbG>Vhh0Z(6J&u!M}#w3G$0vGO(2rN43?-"
    b"wDNj@*{d^+m1!v*hnK(hjz%5;CDw}0`J9I@!jZtgg`n*St;*fQjHGa`8*)Q$pu*G2-d=|;P%H&^zB^H3p1M%ctU=`PiMXn`JTW+*"
    b"u3poH%xDfU_asc-J#iEOftKuLJ7u23%cfAOZaRo~!!;nz<Px|Pk&49}40NsZO`WjBr5^uG3ifBnV>-!Yo+VC#FoF2XApuf435UUA"
    b"wJlO}NN4PjRvQ$BS=AQv#l~NC9LhYKQKzv+1t8bK-W)kvs8Z}PaEu6;Zz`fQ5A_zx8<Qdlvyh@^Q0iD3PjRFu<5ft)&0gFNl$YAZ"
    b"?4eL8<3xEeSRm7iB|A}Gv=PNKi<iq)jb5t6_pYLqZ5C=I(AJnmy{wE-5i>}-aBhM?UFz(Tf)*V1q>u)c@F?(DR$?bdAq}n^D~A)u"
    b"6`vumBfBZO$|+D|g055-V<A8po<|!NA&s^UFx>NkX7Pzk9Z@7WPiU5uZHip_DcLPi9GcT*oA2E4#{gngiqi|M6oyzi<(vWSr&Ze+"
    b"lL&8{wx6AVX^jie$2{^|C@Uc;efov6lAYT*md)$KvPTg3Vmk_+u!;8f%KFZYhwG)}6HWk;&afW8ls;~ImKP!fWrdPXF;Xc4p{&@}"
    b"9L=OjQRKZ*9%i0hU@F24Fq`+ePkKF|DPdZi{=OhnD&X6^@}xgPzSNRXCeSq@Q%0DuK^_wzrBVZX^|%320D{ye`$|?yQ9Rfo4**i!"
    b"F^W`A5RhaYoan-lnr#B4N$DQZ0|OKo#s`7~>}Mh1ofo0{#qmb-17KW%Dtj6u$w;`=Y`~Xenam^|ZvgnMTMJ-=OFYv+Rr6}V6~M=v"
    b"D67mQQs*6I6+w^c$9aOPHV6Yw%;gz6mEu)k2r8Z+0R}PFs@-o)P*tZGkiB0QsERK`WPyXbV_LYX8wVgZb(LGBJksboJSI$Bm9yIh"
    b"_+NA)R#lyOW<KXE_{j*BQ!Fo#w?u6*&ov#1&jWji@<A>V*B@3IRQZ1WmfFc7XVePin1nmE(}UrJ0mp(@IeCY|+}E@l&Z(UQaH5K5"
    b"77u?onu@ci3J!iMqXSq4(tsa5M7Ae7k$QwSt^2}PW&9C~4lCO;Fne{fcm2j!#aM$%TUNGbpxSZ<efF9S!dI(K&mgSsFebH=9#0Ft"
    b"%4u+_&F?v^Y~_l_QW9+5Rn-?MnF7@y37-N@MGIH0+KGwE|0Um;a#Gg>Q#mm&>)iRgz*O`ACnOKYZv>{^I>hT)TwC`__Qd`hm!jlt"
    b"C3~u>z@_S`cd{oWBSK?&OfZ#m!c_XlZ8d?Z6#9cmT-~SO+=>vCrek|Y$`ef`xCc2eIy*-hp|;*hy&P`-0H!9=jR=nRc~%#>al{oO"
    b"%$2s#RI;nE6+DLkG?l>lP%8Qr7Me=wM^2xaIT->^Ro7x*Q+OUH1-Vq~qpIx20#A7(XgtB|w{{)IM}>GLd$kFkK5xod>&l;??m?T_"
    b"Da)>~Ma7j83ZLK9T=wm<EA1O%bIERdf~8XD6~_>RPRJ=$+KJQ?7V+%TPWb}P2#TZ$hKZaKQ(!KF8Z6|ravBMzpv=QHE**?BAeD7L"
    b"HgsHIwPc&5Hn(x0Q$8XUJ_rD<L{bugU}Ab$nXFM5<TyZ_6g$z>fnvq!c2|9Pr5E6rH1mJSBZcS%YpIPJOdS{!7v}}^37v}V))Xu$"
    b"3p#~+Ptm~SmDAZOWwPRWIOdv(l@(5uACqe~2%HeY52QA_sHkpIS6-EuQy(e{VI5=g<ykpW$0~uQH$NA901@cq0yB!`<Bzd@GQp|n"
    b"#LRiQIWIVsTvV{Uv}(r;QPfHH%<I$)M^it)nkT`sD_lAVH>@Ps#}|hm$QeQ$dd`fU*{yz77=*n^4keMbDP5c-Ee~M>rUJ8(?W2=c"
    b"7McnkO8gV%+(J${mV{Cj*2x5hQF>YDwUAyNSJo<V#-b`EeO8Vf$~R9*w8HUkV5b?-#U{k8gr;he=7rfOg8@77&*p_ON%mAYYvHM!"
    b"C^D2Jw(wo(!}f&G1gJ1nZ>W@W&QxJFhHt3Ui#(;``=OxH+y1C`?MP^jaEarX&)AtVUI4s1m%}SZMyl#?lITp511aTzW-PrM%OzSd"
    b"#M7v~eB-1*H$!FpN4SAf2nmD20D1bwAf+57N+NTZ=T|yV3W<Xhvk4{Qd3W&-khVKXl}!tJ^-Kv8PCCeYPfXgG@aTCrm>oJUeu1Yt"
    b"mVv5aGpG_E)+V_EoTV{=Qq{eP6mg%q*E*g6f>p5P-@oBh?UH8TX6N!^_EVy75Zca8a}=B!K?5KjwV9$Avr;gK8;3p-K~|5>6^P`m"
    b"&4g6zj{@2~uIi_O?S*5~VUo}Aq|VPFTRD*!9#^eP7(=iw@=SF0SO7`2kmBY~2?iv4C%XkTh+M`1D4VRWB#z()sTV9>Xlm8g#Q7oD"
    b"L^c#PxR|I}zMls@NQNkWAn!aQ1T>XYr_4Syfm5Oer90?6lVzJ?D8y$dj5$$K&iw>RQnjVFkkiOvl5jrfu^~Zc6O*>Ch~;&|q!`g)"
    b"5EBy$euTQM0}AlX->PUEMdnrDIxd(LjDRn>0t^C5IsJkc$rEED8x5D66G!IZ6X2w(4omsmnaalmrJkB93C<+dpi`^ZW#RHq1T?93"
    b"aMr=k`K|(rQw2|O9gLwYYWd!fdeQ<)36>L{Y_q^#Bt4^2!W^DKyMfZIVJ8`{-askEu2=-Cyr(ivGqnM%p)a7+#-8)7lpnc}QVt)W"
    b"_Te>;%myj7uLS^Li)_}_glkG!u}Ffzb)%wi=Q*ft)+`1UMe8;=Hf_~BrNkxazCom^c_FzdRV4B_(;2X*K;3Mk3UgD5q5@MH=9105"
    b"aM1|jj$1cTyTZ#lC_Hm+07f&kNNUr~LvaB{Memj6UT<8K>a+y0X8O5ONI6KUgPzWsg;6IoQlOS&UMBR2sf7}Sm9jD;g^N-GF6%J*"
    b"8y77^#oMX`3N8wh#dNifAYZsB<)e#jVR4mFWg8<e16FUFsC83Wxl8~OsCGe_l!hZ8v#o<wx{@QQx)M3V;?4sl3%Wsco*5#2_=ykD"
    b"{`2?-GcQtJ66Fc6JL}V#Vuira_(m?FF%o8+(|hRLouJt_kECVoMZ$#umJ1)G`Vbx|bg90OON!YNZkPusE9=wd4uQ@%kA}YT{zK)o"
    b"P{=<|f~b(o?XtG_-$l|PYX}42MlL}{C`{ma7(y=D(MU_Oj~&~BE>%*#<M{flaOg4+EwYI*F*~43syEnDE)&Zj6BJ8<T5qV;8?0<N"
    b"NF4SxABKIPvn<*&mxM8bcwq?6T+>b-jE<CAwUGre0`&nq&6IgTjDY>rtVlC&5(;}z-FnJAP1w<o5#{U>H&wEz{M1W8)r5s7VtPW0"
    b"TlN1)-DD?#@E)#}y2%M?n9}niPK_w4y*2CK2swn(hlaeueIhp1)Di%DyOTL7i)_O>tA-PJqgb;UQb2hw(xE?~0wkh&2%UtLK@Lry"
    b"N%o$~S<%8E%6BTKZRn)B*v2+)5K=Xj8kLe42ub2M*ySYU2!tdD4m+vMilzb~{oK`B?o>`{h{Kkfr85foDMkNx%@lr)^ESn;{N2fp"
    b"DPsCJqU^o;_qJbfRyK68II~VO6%D8<#MBK7hvanlK(&;9*Jmx4Z>VDe4ED{4xN?qh@aal^=V$y-*_>T;r!cV)>bco-LhZ1H5*MV&"
    b"!5I`v?F;49sV_iS=*qhYDw)ixt2`lW&+vqya)B>}RT!1J70hX8NDI^y@17*;8WyNI6a=@K;?DtG*`m&Kjq{a=>=ml-pu=6^R@@Ux"
    b"y<*MJqpUs4lY{#pe5M<%1S7zV8B-MChLbim4?`y*mO4oTI6T~0pEmmV24Nm>R)C6YQPr!y@<3IwvuaT;jI)qCOcKY;7Ny#batU?H"
    b"!bB=%|C6^H%1nsu1+}0A+iPatVM7IZ=CIrro=N66T5F!gW-Ergr*fa{h8qEmr{5gFMzp5jPOmI&f_WHq99225fymJ~OvbcsTA-)Q"
    b"T;RsBKu=J`&VjgnVV=QH=vvHGrKM6_iQ}V3T9{{0=2%;{r6;C-e=32VvHZ^tds0?OT!FGUsASLgBD&V{$%bhrLT^1N>0zd)R%lMw"
    b"sKN&w=j@`Go1uSs#XFQCndnr!p22<F8&z^8hgIFMYH5>{RJ|UnC!=@px8Y?+q2sc7;$3**aB!=n@_1b2jC`HSW4d?D@@GH-z+oeI"
    b"&%e;opFqzX!{eg^;isvZ(sVU3y5U}%Hi$Roi7QZbe$hN$(N&bv6379%Q%Fh9wK-5G`<8^cQoJ}tzGmTWh$_l8&7SHD!f9?Od9Coq"
    b"r_$g&Uhc=C$xd;w&5RI%Z6bAA8u%clggB#YOipXn;ci1wnc(UTzn@w-9NIw9_IU&wc?1v;NJUGlB&_4lMVOsr>5IGwZ1?WiOK|=c"
    b"kq*$xF>y+^18rv1=Ug}?!%%fdW=RvL94ZY(Tv(QMlnDVT0TS5s&#`*(dU!%ceID8-Z<uUj_cp*OD|6;bqGV5)lC31`JP<eWG0{-H"
    b"Rfno;?qFr5A+48YEiud+&emfGZeHldOV4J^Fq|muO^GCILbC){{CHsCOwC@7IO%c0nTm;+7UD1}rJj<Y5R_pS-1bg{!7}>^hv8_S"
    b";}lcQm0*SFtRl&V(ut|`HcKBSA}r=(kbhFVUU6#5ufaUIysm3<9y&GOsF}SA;6iM|qYqxXNd@jja{*y569%=}n3YEE6<byD-}Wr("
    b"8G4c@>&Wa6Q|EKL2l1rnDr^BNL3pk!#wG?F-196?B712F3Vu;rP#X-%uG%%IM_uQ!b`1W-k;O&lFZp#iVGy$jdi#-b!a=ceNU!g0"
    b";-FL+;Fwx3A)yKzB%pQb_4WyJnwg`sK+F6YKm-&QVkyp#1mxs!AOdcjXgklA=fSflZ((UQg5sRf=QU}CaI#Ys3V)Rw;e3cN33^j?"
    b"P$zo?FVWnfZVX2>vxrxuDm!{AMANf`fJPUhi4O*f;OAt5XcB^G6sH>#(X2Z2ch-3>1W~|lpqBWlZ|vM~^ujzVyC}GUU0#A$7Nqbz"
    b"C^2aEJbu%Ua$p&GA}I$na2k=jWP(6pXAPFmoh1r+m$O*H4S8ZdLr>@v@}yic74IDb4LV-Dv&F~0AWzIes;JM3v{Vrx`azsm04G&I"
    b"bqW$y&~M0-DV=7zxN<_NZU8eVFUT`d#<IA{?2sqh?>xi~!wBm+sBrp%JTLZjKAG2rRc$m*fk@qxkp*!=Sf%ioqS2MHB?e2`qOu@P"
    b"vf02e>Vi1oeXJb_h?9f5`Ok7goJn|A2`g`uN+2k2=d1&9a)c3qRr5wXY9)v><I*JsIL1mHh42R#&12rxAu|e+Ft6)6WDd`g`hm0N"
    b"iV#lp83V$PC&DSvmnb-ntYom~8x|OE8N#m+CyC@R5{rjp1aVg4F{nu=uBm!0VK=ho^Y}L)&fsTVwY(rs_>{Qa<g`tMGbm4)BW@gR"
    b"1me_Dk5yLogg6PiQ`2AuZXM#}dv_hQc|)8@CkT+<9&U&;QF|BqPro6~=7%I=hSnS6{Crv<&P;8^4zcyRAx?N)Do~)%kwcsq5R|!{"
    b"fGKI)u*)c@;*=nvo()T$qburN<dzgG3>1%;gL+0~$@EytUE>zw8bJ1B01EZI^-RA}&(H3KdcqBZBu>$lbqXB?oP$jHzEVgzV@CwB"
    b"-fxIgWkLx6I*KRaX_C^Z9*kGQD2EM@L6sdF>+aP2P|Dz$swUc$m>egbnSkXfoRDTcTa|x8OD1AS-+(4nP^j6EJ#Ce0Kn0BjRo!!7"
    b"iOErbn+Ge-q|^y^1*)d1LbUq;yH?2fQf-$T<222w^G!S%)IK`A7E(*xvgWwDAbw}`!aH53AG15c#v9ivgsY%s(7}R2G%L854sY`E"
    b"FhG?#3qc}wKPCpre1d#}+DsFK<j`AO;^LOPSF=?$D0p1$1|hQ!xu8O^M5-pt2@P%LSqPVe*rGB%H!exWNg)$APJEG~DWDad;7gsj"
    b"B*poO#&=K7A<L5sK$m?};q*F=s7TZ*?Or@=U{4cP0l#rWT!nEt2#vUd7mgTCYT_8?Yq*ak6jFz6z%80*;R!SoiK%2y3DB8#N{l9b"
    b"-N8y~M^YkBzHJOM)sydY1+iWIkUq~|`uOF5WC@ZrIITV2>7USk(Sm*ASQq82*sv1h#j-$5j)y0LpXLcJN)zS$0%{wkl{$*ffT_i)"
    b"z<q*c<j@MxS2lfL)p%{kAh)}$l3Y~dtyD<iw|>ZnKuqd+z(eVt=nQcmyjBTpJxs8Z!(#pTG+^)i6T{@3v^Ymp>7SI<9^~iG(@%bZ"
    b"COK1!O4l(iXc96fh}BhRB+;Qs)rf+TusE)y#_}aes4Mx-^`!6y*+NW)>pRy|2SL_US03ifuLL8$X8ALRD>*5G`u*d(s4hH6yXcxD"
    b")^&arS!M9?`hqK??0~$^&ULtw`hXphd|s#8WoVm#yd|!>#K4t};3<!{U`@f51U5PQb>3NU4&giM{LVUYz?F<MrG~=H=@DGX=&*bH"
    b"a(1{<6na=?EB}+!I-mhg5uK%N1y|y~;;+_)VX6d|YRF6+N&I2TWK)W>%t(viO5%k|=AKxhQa#D=u63sQ3Y)Atconl|riAKTO)LS3"
    b"hcl^>gW@nDNn)6%Bng{*-b3ZBN&PfidlI@Go1{n}Jjt@MKRc0XHosY+maK8==|ggvd5&1sWc{i@W%~h5+9RW}CiDXgNtlN@(`SG<"
    b"co}@)wl>)Wf+2&uhS95zPZ%-~SCo;t5<N+g<s`~$CT1!sU}Fo-F;2L)s)C)VZ`S6@^Sl&hv8T=C7kuN8sZpk`w3XBeqXITG6@zA("
    b"VQ@&Oze)9o?hMYT4+9JpZfFwRhG6xo)2z}1aGwXj&ka|Kq)OWPSVeF_>vRGabhf)#E(GTc@hP|OyiSl6h(zPM;Y!urgAqFJw9d?t"
    b"kiy$$Zl<=rPC;v8?BRwhIWJY^`X_)zH72T<QBi0W6;l8Rr^0SMtHlCWaxemR*DNq7xDwWSr&7-X7%A;(#=ThulK~>QGN=kL0MU10"
    b"+)Kv*m_;>9zWS7{XxnR6_XVzmzOJJj=23ovD-$&{AmXG2S32pdki&b!l~8XxmVOA|a3vP55VC8*l_Tqv@)~CWJJ3o}Q#g<Lnneaw"
    b"23IA=sjC|Ef+iy#JPzuNFe;7H&%(ZDVKvZ7Y&(j;lyX<RwRPPn8a^{hgjRB*U{tbsy3;sS-hz-xxGUaL6KjBrtOv$$=CnFDSZ7t;"
    b"s^TIxy(zacVPfL-q+MR%K@*p&5Xi}|CLwR-Y*JUzlzgK^X}zIIsEZe66DNe(;GT63#~99k@&g`qI4#K}bABp6Q>t90cvdndRv>Uf"
    b"7%QccRaQBEg*u{Xp_QcBH;lEFph@vv42n+u=X`^e+X%3?kaC;zouw$Sl6(seGWC-S9IPbioV7c~jaF6<@5WhcTVN&iZA>Z6Vitgv"
    b"RmsmP#_|nTvf06(3O88!{2{Q0hl*B>NP(5l%i7+5S2AO!8t9FN@@;eopJ}!ko^`O2l1`|snR2LO17XV8dK~4(Dmgo)MQX&%oJukW"
    b"IXI9s#Ck)O9o$Z7q2E<&RV^F(*epkz73PD)L(a@MRA~bV*))7Zm6Rc(2*NDJ>!-iNjHl|voegPIxK&OHnC6tjl9h<ZJO)k4knHLl"
    b";ha`3Bx%X`_tS&}yQC5i>DrTrMC^<TI-O%7%ME9;pHk=f%Joi<BnXly*%<nQI0L8VK+KyNnMG6`k~?SpIANTmNWg}krcxI9EOPGp"
    b"%r@}4v#LO^FmYPvLc-IB)jin)4pst@TqFU-8?402=YZp@-e6@C#eb!^IatZL0~m7Ob!RJQVu=uVEwGYOyDabPJ7bb8O_E+_3cXS$"
    b"33K16yTs`@B{D&coX0kjdvA-6EYpdS3*^L4M&r+?2jmR$l44zXl)yRU7(#dr3*@Ap6DdFwX@$YbG62hPJy{e5RZ>%(`F|jqolrda"
    b"U7qq)03N7_SV+&l5l!MR)OTOScB`Ugq?gB;{|uyQs+i+F?KRsvI1+n{JcD^Wt02vipiz-KunO5Kq@i6dcz)bG>k)k1UTM{~CFF2L"
    b"84lqa(gaG&_@Cp3G#QDmgLM{u+5L>*RS??Y%ZjI57l^7LDC+|+_*(EKBp8lCO*eeWaU<YK^FT|sBrG!9(94Zpc176h{2D?pIjNl)"
    b"H&e%&XChzZUFH4_RWe6Z_&$6?m6uGiNjq|=5-uh68NQ*)N^-#P%B+GaIX!^_d-;YcRZEf*0Ar<Iax^M=wKIoOb-T=qh7}MNcnKjF"
    b"Eq(O`USeNxQn?>@B=nNfOBAPe{iBpk3J|BTYJL#MV`BreNZ;sXm5rL?5(S|coHG)xnLQUjzLckICa_DLE5t!B9YU;UY~pEPEv))0"
    b"?aLNN0n8@3!r@I$e1-@};S-0i$dqGeuh5&b<5I%>FzXX&<;>%xLQA3`Wp?b6K!z$Co0sT%uTYr^Fom<hy<TEf6&%wJBm;QuJnAli"
    b"xfH!*(*omEFs&8GJ7wpiM7pEf0G^cRA;ZprJ*ErC5K}e3XQ#r0Kn~9Ntg~PW6;AL~DaaA#VZ5Ax$2s;KbzD|uB%m5zWGuGnHIrM-"
    b"v@%_It?W;Vsc{rUn$<k0K-zg_&JUjFH=|!6@iz`gn)?rFJk5{6U8)}rL{a?-KVJ*lCY7<-wu?_m2Cs-vdY7%mwj*JVGG1-^m7tz{"
    b"l14F#nU5^Eym6AXjnS(1{3X6Cv7*#hmM{@Ss%enD;dC+r3UG}nKUn)p#pJ+YlJOy4#yb@g_?xfYZirJy_!5i?Ui05E&O*fq<!KE+"
    b"B9o*(SjCt#p0NkWNvbO6@!(A?l(Un!s9YnThmeyBL{^<$l@_GQ!LR=xVQ+#Q$&zE)ZYV@r=VAXF`#2YX8iVm)R&|$1CW}Ej-Obcg"
    b"aqhs=`#44r(zO4MxGGwYK$@yJq4y$_Y}p5}m25PWYV`$a^1K*~sGB>XWYNUmCWWEa9RMak2$y;H2t^#4q{A}Zy&f|L)9mm>`=(ia"
    b"atPBTU$jc^Dm{moCIRs{I~-IASE?(K0)d`|ok)xiN@RDFs(7A}CcoBS*HzR!2_Dt09T3b8i`B&aCa>(M1v}*E<CTOV?WPv=k5?-E"
    b"fG8TTt7J=o39Aq<>Hfn}{8}I#g5&=TUfD>9B<UmSKAUWE6t0!wp+WFU6m|Bf-#*)6&qY2Kx+Mps6hq7CvqJT3+f%AKn80~^J4AC5"
    b"xIsL;>nTMvy~?Ve&$fxpKnto%Uk1|xQN8FyRe85k^jZ{z+TB3g73sVlFC@r$6sO7|=Gi!Ze+lU~A2K@X2RVsyFH)c;<g^1mFFpLA"
    b"OpuRuk^vF4c>-546W<SVc8Sl2H>(J8vUeuZ@Ig*4Obv2NKu+33HhVY!9@02Fk+n+V7Q~ce6-4f4Nhl|&R#%DND>$b%cjQ5?0G)Ql"
    b"u)&`@x;ND#$AHnB{w5XX1Ylt=+(|x%UHDjRwMP*7RC!wUvLJR!Xi^w!Ia_3*#nXgt%)zH!=FDle84d8c2buKkxQS#*J4q(Pyk6*H"
    b"7sH>eYCH740X`MtvqQ_bl!*BA_W(W_N8gN$#nNM!(Cz9+P43yr6V1HO<=M^Te>V?bSa`7DuaZ~<2*oMGT)89&g_8CXNm1G)*)qjl"
    b"?ATTy^eUGx5_S0}ii@a$F75E9ay7eTJZG4xtzdAM0{K1=YPT*HH0GTrKqyWiRX2M#4cjOnxTKTb6)USJM>3MT{D~wEx~S14TG9EK"
    b"b5K}?eWJ@L&cYwBGasi4kFWY49JI(|OqcC^R!{b8Q@ZRC9Q1%*G5XK{gM%{kuI{f-4ytW~qH=F=Q20H)^${m7=t+Mm$A1^<3wokR"
    b"klMv_c^O}l+TEni880`NT|acH`@1RV$upK}&*^#vLC;?=ZHZ+c@0<6KTuIFd=U_KB+?^@tDUSpC*p?}|S9L|KZ=Mi*m4v4O_V8Fk"
    b"2xr$S#ja?rK%CTOP#)UC`6a~pR++XEasK`Dg*YYbp{w@RM4T$}rctG2NG`3#6fsUOyTjMH5tCke1f4c|W&@{JD&u{VSDUU>^ia-J"
    b"W%Q&$2{v>xHkUISdTosLY4l{{OP-i#Q^@GqC?{e-^~yiF1Q16}m%al=Ird79<3}Se|HPC!B%m1yMi+T=jo5u}dZ!s{Q4c}LK?djY"
    b"Kw?r<{Kf!_l6pdVPw}BnG=$>bghRW{a;OV|V-|ko8e9}LF+Z&KQ26PSBpqh?qe);C!?v<^YPvxyNxkG1xLWC`{oE6urXQkgsRf@h"
    b"Z@+1&MUqRpD{%!b(6S9Kiz5dGZ0#9-J8*(t9M|dUB=QTELP$poe9B5dF6VL)hvIKh;um^h*NCiJ#LEr9;eVptoXjtdRBaxJ%Zg1E"
    b"nADe!HyOsFT;gQ!3WF>6lv0`PQ}E1M=pL$$i~g>aM5U6F6U6GCN=m#L|1iOIka5+-IthuQVxpfkaW3pN_GkO&4`dx!tf-40y+5J~"
    b"0U%5(e4R?!CYi(T4*v?f62LMWz4q8C%DF)UN_AtW!U_rTLrysoit+>{JZ*=4Nl+BIBNDw#wG|YF4Uz@ynZB&f7<1qu8by!H#6?6$"
    b"h}(+ep*uk7{-(esf?9Ea@?Ows8{<$aPeBipl;}vkDxNUGkZSiB9G9*H2Kh8@B3kYg=KlxDKu@4LJt(-`mBlE$6xJze8FvCzFN#@o"
    b"snzs<sy}V$$#>KLsg@ovNtBoTkLX;AI#gZ1p8s<YsXxegh#pS$mQDz-L=*9$XeZBKekCM-kkvPkm^=1)fx09$c#lr>vMQRP+QE^9"
    b"J*}%et}zP=PsZ<7I;b20%3My$N?#49W?SOsGlkmk)$y?8(N-dQuB@)o+oY_lj+%A!`O<TNa7YYmbi|3Wa(qM*)5`fM>!Pa6mh$Mp"
    b"_V`>TTI4&Vs}agd);OdkShcE4_u!JP3~?T2?NoqG1%<Z6tX%IblrtI{tH$42t2=)B#H@QLT8ia;BxU{Q=SfXRL{O2(J~1mI2HUG5"
    b"7-%&yYZa}aG25GkJU;jLPi)wmResI8`<N>6MI25~I3<zakn2j#`Drg@w<^dJ1d{9(c#Z$tZt|c}BCYMpug7fWkyeTax(B2rX~il|"
    b"P<TQhNGsNWCFxJRF`!m{>FzJu4b*z1aFtQuMdeD<D=E<rD<{kfHC_C;tzWS{rlWmU&fotQgepme@<HyGcuW0*M?O7Ximr<1!U|XE"
    b"<xhi1*iIq8Z773=Nn{DvkGe&9i#gzhTfFI@HmB?lD|<vqy(Apjb|N>~D9dfrc5MY#V7P&bYZIgt*b3(Y1-1wrN6<IsxtuX<rv@%c"
    b"HrjBph(O1WQ_+^~ILR7HS1H{n*!30!E=nF1W56+O?Tq6S2<`X^NTnDFLK}l3dJ5BMsmeE21cthS!Q|UiE(T-5@%lhH<4%TA!Th?~"
    b"-s!kR*%5S9p=?*ZFrSx`oge4b{ZenwAMGR>ebZqxly8$g%^*aqJUEK|;OMzI5{{Dlk0Z0im!@ZzZk3q$S5P*haUuya*r+{`CZh*g"
    b")q|>D|0HakTv3(=8^u;_I|XF?CE4gzLnv52E&!aIQw0_`iL9JVjR0XpH0zO3#HwsOqrVn1y2z3k<fFcTTl#?))9ia6EJcKa*|EmQ"
    b"zZt><h=?MZ50=WT$bAy8caML58vK+D5c@oCl;)`k6orPQ)*%g0d++QbT=6Hc+aOQ&D691)*AlUeFmHs_o|Ia;3DLT;oV}P@4lvji"
    b"XNXAL?0IOWX8U?yOf4}9l;E^-5|-*P=xcX<jh>6>qFKFt%4sQkArjKsvv#T&33YN90l}qJK54RNB1cxWJHLO!{`WVWf3B0RlK8*>"
    b"2zV(HsYAYD*wn$LgF^+ryYpE)*{B`RcvMV+ONWmJV^07sRb=aRp~i<x$!G&;mk6)z68SShUztlgugv4F%@#ftDXpyb^WoFNz;$sZ"
    b"dH9qwg`F(7AFmvro+Xj`h@bCeo*YM5h9aL;gFqQo<M}cq?ZDtc4ERi@y2&XlBu&?3s$IEo3<u-8=)>9|oYoSuVj#h^7=|~1>c$(("
    b"th0toi1ap|P;@aQPgU3&;_5)G+I(Fm4l_sZct6pX+v;00D-ku6ExJcmmd8$i{mo*h>=9v}f%({7lLSs^_IRD0TZn!{s8bj{?N%ag"
    b"#0B<Zr@9o;Bu6Hs!&4qb+5`HR_OIC<KS;OEBGqFjPqi0}HM2!4fg)(@P+`5F>Akj-5_ayBh<^l4kadH`I({LUH7HvVtoxlr2(5e}"
    b"_J>#JNR!zG{n_Nqhv$`GU(eQy+%#g55kxR_zx9RJqW{s>qSQ>UowCL9D_W-4a{nruF4!ZS4W~p$8hF<iU+cx&uMz-KYQK)msx{K-"
    b"DO)O1IaqFzQZ><o4*kuClrk0E<mlJ_NGXXkDi!~Xo_|eWMM~waVoEexl2SEc;t33z2`l9VXczRXo|B|G1&SprwUeO!@c4aldSdUv"
    b"@b{zgb8<12IQVHYc(n9M_nG(<p)NC)61<l3EC{kPYDVJIsrkx|rJf-l(xFw;O1?<DB-cR^`Y+0sTvaB>zKrgo4jNuvK1d*{5*}-d"
    b"^oZ&}F&c@U%=@sr;QkBO9Tpev+fzbpBsb`0&cXCBc`92eB9ykj<2woi&^ufYEl?#Xp$N=Xg4VY7*QY0XI{W_{&QBHkXv_I6KFpH$"
    b"lM_8*3p)~SMGDSVAZQ6wr}So6Y=^r+N%yAfZ3b27*GmruX#wu9A_SMMAsqysG|3;pXzS3v;0cY)vCz44fcBh0bSxdG8B<u#-$P1q"
    b"iF#Q68resnF(IhO0kjUAoFAnWb&r8Wk$lKHKshX>9mbv!vf60G@MmgHwVA%0#HZA@@XXoa;4F9|huVn7iBl^FIR2{!>m|<Hq}Vkw"
    b"<<yqt$0ID{Dg-~VlciXV2@Kk|^7eo-w+@w}_%?_jkb{dBZ*Pr?W2Se6+cy6CljzcJ9(xcKiY;95LKUtwF<j(vygceExC+gmKHaQG"
    b"W(Ukm+-_cUq~iw_=`@$tV4;-*7+VO2s*XZctcgXNx-;GGbbu}mQV=}3@vX5(AwY%URRnc&(x7oh$-`|vWU2}+kIVB6T6^=Th@}vn"
    b"`M$8Hnwf3+BsHb`yC?UktxKGYG~(AKTbMdlFSZv%9azn%>Vl@rzPz|s3RO_YK{n0wOXXo5A-U(}lITSQ6DxWTK)WYXNNR;!@Y$|p"
    b"6Iw33euS-_y%VTN!9+FqY}ItG`%onSt?giomP4PUYv0tjzRKx4{iVF8+>+Z3gk2UCe8s?MA0dgxGD#sjZg{IwXW;Hj8In0iw01n*"
    b"3S?XSjuE-K8j5kDUY{~XGwMVe*ImX0kEK3}$L|Rq%NdcotZ(l@2fng+;~(-A4&duhsp}vsD`Ipxt1`4Bo%w{#l<0iCwgkeD9qbk7"
    b"B$5Wi(LLGgqSTOz3ZK0wGnYmi1(@mmhP^I5>t^@?WEE9|JzuIpT3Mq|#UU;T)LQX~K*U=%l@?;dhWtJHlIBw|by=!~QIAxKXp{WJ"
    b"FOJG=ki=^}yPczAIYpW8$-!JZoFhwot`1fw{VY(Zn_!h9I?9jTohh)&4WmI^g4F?#()cRCDk}x$5z#RUSY_fUZAeY9+N8{n^nGoZ"
    b"u8aq}uLoA;dEe1PO5gE7DZm{023VzloJo=6z{#AE3`%BrHAw5$QLWDBC)KnUEw1*-BCRs_7tcWyY1I{Ox9D`z$}t$5z>KJ1k=9DO"
    b"QS(4q<!%DyY8deCQu;#`p1r|7du6A!*+;HO>|jT=35`L(a)Y!I{k4^|8l;uvO6<x$v4*tD3d^?g1ZX8J`<&Rn16oN+WKDBdC!iI|"
    b"&-zmyXvH|*JoP}^F?=$-3yxkVZyQ~N&EpiDv#zBLdiYCi^J0G=t%kZI;jC~?+k02{-4Y_h6O=ZKl~`4~hIool0<bjp3<eKY)f`D-"
    b"MJ2GRR;_`EH+*o8RTVOTj$*CAs@;PD)c6!wmHkd1N|nCBP#IL~QG;1D7%COr#AWUgJ+j!P3W2Fisr^~@9}E>yA$icfhQAW3isei-"
    b"7_P2Ks(M(^jvwDeRToXxbHqFL-&B>hWHP%v*IiVVuxOG5Jnh`6D(Qpk1Tqp;ZG?KEBGJd_RJF)~w<GdGR8;}cn-kZUmRp(}$Hix}"
    b"+fOEBb+fL|n^g7JOM|L%NJld3y^vc|pC!R@l>Gu#@wDI-AMW3SsoJKDc>!~xkEt$(476MHV5-!i+J#9*d4}bx?yeJ`>nol!)mzoO"
    b"?k7)}>aU;gwo%0iT+|^e3F^?yu7>6bf(imdb7Q~y5md!Z6E)>Wa0u!Epmw%iNl@AO+IeU=`-Y${CHoV>=blUC-FB56M#vr)4nd{G"
    b"o*5dG+aRb==u5Ep@+=>DOBv`fq;~@<6ATrWposK|tqAI*{6>>E_i#c`*^e!mh=QOZK~uhzlU?N3lX5#Ys@}Ic8s`ouC3&GYnJNlx"
    b"nl&N^RZNw5Awq#%=_RHrn+QkSC>|AzC{wxzC&w%@loC*MIQ$L6uxDp-7Ksw&tq6y(YJ%Oo=~Ux!uA~}Ibb(g_b?@Oxxx%E%Hk@$S"
    b"s78dvl3EB2@ef}?q4w0_$Y(pkopg57H3wt$Hq<MZ#=y5Q!!s<+#ga2-dKH!$Ozm+_L;y4YudtMdqcXvh*b+0ak>CW_<y=kf@?CQ9"
    b"hT)Z?B)BW&F~N0FR<IjcVR*g!YBzYI`}F)#mk@qn$IbG)LZk6|w>y&SB7PfPEqK9ohiziO?As;bSF<8|r|oI5B6XLnCwtwK9o^ai"
    b"Y-v}UOs{=06|g15154a^u2}YbB$UV2^{RCNE2Z+pX4qX3dTfgRMx32k=SpMh)JjlDO(g$%Cmh9gDL2{3pRdMrt5lv2yqYzpR7sG("
    b"GC=o<U8}4^Y`#9ks=hrg?b|<`iW!@|>VDQ%;sK{x=6mMu5|P<RZN1^ERLWOV$jt5GmP7|$Fqba8^fhU!Z9OhAwI`@n!BMCBv&E=-"
    b"{~v^v*mKt2`?^WV`G!m0(?1t0Qx#+vND#^ctVl=M=Ga@*60q8mf;jVwF2=-)P=NyBe79s`Ros#N%=Gih#ELW8ws!RgU)^fZ?QyDi"
    b"7b^_sa<Dzm#R{9i_CVqL$5%<4vXk@*cZ}*u5tewmU&bvdy&sIjUgAsLwTp<+HaqI|0IP^}!Bw$e>h9kgB=J?mYDidCjzBq|!(h3h"
    b"cjVK-SJ`Nw8z6`?`Knx^@+YsGe3h^~k75n;iImW&BMvjc@=|yI`GE{>Fg0>oj7%s2R#s~Y0qp``ud)=G|7M$2UhXbtGJ@1?&)8pQ"
    b"=|8`v*_%kAMiohK54y7WB7zJ9ZAUx+mM3~4z%B=9rY7uF1M>*5lF|%I39{~h)ppj67R2z`0$ADQBN)30Q+0sFNOK}DS$vh2RXsHO"
    b"<EzB~;1vmvkN9d)QMPPr&$fEVe&m)N?b%jsm&iD^jBo+#HX(Gt>%?F2C{`5CNHH*hxi$>4y6fYkq%nzZHW`|CVpzKXkZ0O2y<eg("
    b"$)qsrl2%qM^jt|Sje&X*ALCCYSv>fXj&K}1sZ<PFrz5akk4zWR7h3i|uULFldGn*yv;|fLuXbWF5|kq+Zz^f-p@nngN;5l2>=FAV"
    b"<jV6OzS8frquQd?8>K>bwe+J-;<lKH*MzVO;=o9`))$`JRZc~)OMMV_s<@nN<oO`1s+8$QpC5!h90CX=j-E*ca10_-(ThDhYC{2_"
    b"P}%U*vfvkWL)Pe<1HzJuhBu<u@XxC48xfGSO&^4{e|U*^PP{BPYDX*Hp950!Y}@-?{{G0*9f~Mu_$X$)bz-jQ>q)jfA9KC<90)Io"
    b"mq#5h7CkzF!n7skig<--{yoons-hXZ%p=(>O9&qK`Qk7ISjkEt3wq52tcMIerCOB-Sk)HEWInDj?jAr2YOJ`Unk*0pb-9vTlCb{%"
    b"apdU|g3iV0HAEt;WV+h(g^G%ugq2=IlA%*z5S}IGpegrg{@h?wHZsUkgcV0EPfsRDkFaWg#guK8B&;GCjTo!@ia?oNlWkj5?SKMD"
    b"34s$u+x)1j?D0%kKSSzPkM9}f8B&{+n06OL|ELh_=1$ZKGC#!n`^O#GhmO*bBN(@6EZJ!Wv&-lCPY()K4tmp{yYN&lQ2Np9{&*_8"
    b"GGZFf{CFzpd{c+}aOz}!OEAW)A5JBLk$}=(9!_o0kG3981>rN(iVT6yJ;4==I&MG0N<;5fp!OrIJZNxBulf;IrKKp}`y;Hd7`BW-"
    b"JoToDYvD7wkFa9LhiyF5ss>hsK-@=IugY>Tv9FJ?Qkj9@c_d+#J!6J5-A*8gni!$sZAik3LmZoM&=RJ9w%;IdJX8fDtoEHsz6&yI"
    b"e>E|rJo!V$0ZyGtS;AcVSy77wNlaD7mz&#=RNN?%5Kg7LkNnNkA5IlAqNVgJ?<8oTC~xftPGwkfq-}mUwadOZBOL)RYLy19W^=-1"
    b"tHE7jKkxkTr}Fs6*mpipDfc{k{>M)FY`K-*&l)oKpcSm~XvaZH@xY}-+8@R6)P~1nF;IIvwQ1plj@IO<M~n#z#7b1kS_9`zn<l7~"
    b"dQ#M0ffa>HzyJAiaz*CIS&PV6?7K=f#}o0HN^Q}X8$EC%sC0HI)8dw4-p6c$5!O8MrLMrpO;$^P&Qtc!z)Qbr7~t8@!O&2naa}xh"
    b"sZIU_r-r949#c4m$AhQj5b@Jzn=dDKB1oAb)pn;TjzNvmKYBXv#H1RpVGZQ;gxs&#YAwyCsf3)dc8I5{$N^_u{6j?<4mB5)_!6OF"
    b"*X00-MMY^yW>`T=^(1DC&_gG<mAZ=1)8~4`5>tjYk=#YjG&EHVzSo*vp^KdlQd~EU38vakT4te}FqJEjzj)neMMY5{v;JpAtsDjc"
    b"s9%z<*5>=ec&hL}B_Q^PPJet*9-F&8HkXxZDV2W5V*sHQ2QL7R_W4j!WlNFbbDRMogJkP}BbB6MXJKxSpSXDXCL%6OObZ0z;1tQV"
    b"T{re&h53u<5dv8`f4g-}n0DzgT->ZaQGIkS#o<B?cIFq#2t>@}-KKE>TYb$JfzxbT?Jo6o0Bfo$1Yoi=%A0tO9ctd}oZF*w)Lt7$"
    b"2HTNeC#h`F71888q{fQBl*8z=Q9^$DRX-&b-Ic+*wCpzaKau*P<at!bR8hwcNTmuuNo*B62<edfb49R|eCr(E$#{&gd-gDBcQ@w)"
    b"KL~Ecx!J8p@0LF{>3CxNAt!*ZVTZrSuGoe`%g=1EuR-=0#(zimOtG7)o)u`GCQ;kAFe^X$9PGCK!`Ogu1pP5hbxVZ=AVv}+xh5=*"
    b"^VRkF5L{E8HHx3owLu<={q<gZd;Msks)mWs^ho6w9CN4|qh+H*lX+M%OxO+d!;URho9h$Zru2AhpVXj;y<Q_wc02U8;N?8-Rc6CN"
    b"h%KQPkuTL%v&^qzbnWnv14>hKY>PVJu8t0ca>ArMCAY`{t0=&b!q8PtkOfx`qxArw_6Cz<nbD!0dg+4D(>4_@$FfH+eog`unL^1L"
    b"O6>&QD=23Cw&)VOBY3f6ZKMx&Re`ZjCfuiFz%D}}TQR2Z@<5~rdUc9*MY}sziKMw?vSzEO=9X0Gd1ftD)tFctb%`0CtHc>h#LG8a"
    b";-NVCcmk9X<)ik5>|UK!J;Fyk)IJVIx;Lg@;-PjP!wbTktwqMJii!ulF;bPlLkYTL7~=_N@KEMzEb*S!D`6V4F}vP$AJ{pBHWw0u"
    b"m+uQ;p9DkLE(xdD4Vx*M>`XVB&&k1|oF(l>-|kEwI*Bk+QHjhmn%bqrTkI94o0-5GvN`M5^C_SYr4r{PLfz5w?V~Uds>a^9mHY>*"
    b"Caf`1^ar}2>L$u`>sotImG*Fs0VkoV!sUsfF9}rzZbl@N2&!U$pr+7mri%KY5Jc(&EyP^;9BKK(MnF~aK`;FM22>^2WRkw%S-)&W"
    b"@y;FYz4oB00-^d1Kx#Jz&8oH+N~TIbOW{u+$yB?}V$>@JQ)NJaDOu~gn5z9A^hcgC1ydykpQxz&m?~44-rZi{Ots1G+}*ipZ{DUd"
    b"l6#|OZtoC)a!RGG*JAe@g{aO{DQk`dYq?iByE9(&e<SxQB#x(YLe&i*Wo!ImdvOjjJe<$H3NN&!Ae%~;D(+hee=7+>S3x3va`d87"
    b"lr=o9J;zrME7__1>B7beq9#$}O{&TyNvBnPfpG);z+QKz_R`0IgFd0^BuD>{q>^6MBCix$f`qD5rY)vMKJOp{#M>iCrS$j8b9{No"
    b"K(^xBaNpTtsLD<E&thLCfpP%SR%Z5+;=%)uB#@7@sx1PNJ4<p_9L@-|c`p7h&N}4;q!&ZLu&%%FQ3tP@r3^Ks>1*fRlFc`7VzDHb"
    b"9&q;1;;b@L3YCx!xI>72nSBPVsn-F8z5jpI?8rgH9jWb-^1Hq4*ga8>YZ;<UhOR4ctt_x?wa=?N?EpRobI!<wYl{RZGpx&jYkAz<"
    b"<yHg7wN=rfbg!My1j~oZ(XGDZUlafciWmqcuBG}{Pi%jGz_m!|s_Ktkxv5${)KgwF`S+qGYm#^O<h3;XFuU>Nyr=wnlzQ>~%vS6d"
    b"sR}E5;>Bx~oHQkD>B(!aiV11>Ne}F=pYP?SykDDhvUiBWYgPHPILnsgwdBYvt=D0uMCNP)_9joTrQ=oXrh4$<QS@x}67<OZ1-nra"
    b"kK*n=4{T#|p}5`WfkpAAT>P5^*N!7wiXT5+JHhSps#6ZSlh@icLIhfgglX|w<U|*BkcTQM3iuKS&&K1X<CV@S-fG{!DhRkRg0XM2"
    b"C8Rw(t5m$EF6l@Dwm$$V3yaeZVq4L|5292u9C*oVBOTLz{il3l*)JnF3qRpP_r!bPtjgPHjrC81P7PbZQ4{Ri(*lcOhuxoRCIneI"
    b"uXIFl{+evHAmgd46TzEc#a*c!=4tQ$5bjFBC#o+eT<Sk1mIDUaTsw5Nq}c04w^Te0=Q5AxJ8&m>E-#ZUmQkhy?q(z}7!pf0GwJF{"
    b"Mn}WDN+sJ#dn<Ju`1d^N#-4P4a5+KyuSbXogK~MRP<8agpoOmCp*WJnpfEvZ(vGeP2PVjwS>5n{y1P{+G`0fITc!mcHnkKZxRq7*"
    b"Rw__PUAYk&s|}yj*ZncUq9ArJfmtyP6f7kmjiJTz9ffEqJVLSlYlnlB6eAY6qujgC;HuOya&i6Cg2A<`;G;=@<X^l0z8q!1unWL?"
    b"x1X2w_qTysrAy_^6UJ4vO--s{Vz|b`ue7l+)lJMt&xf9pWoE)<neP8u=nBKwQr!B00F{G{lgNoiR{ICL=tG#xtpK+u?DN|HWqLgX"
    b"R&ap$Jg*EbG<S<eNB6vv0nb=}kNbIEd(*UXhYd(bmQakQevkevuTAMgB~6J!vUcTR3Z+Qov%E6XJt!xA&?O{GHZ8fo>kAg<7{T>3"
    b"lagy}*3|ql^Ov~gRe{E~qOF@qmia~(K#dIOJO5}LVb@JB89=-vcbmOS=;qz>$|H5tS)Z}Q_t)-9ME3GIF;b6;K>^vNB2VUt=NVoJ"
    b"TPezVx(Q@SSR}-GMV(EJl)t6jmv4OqWII_*WVeSUM2^?rKd`zqoS79VaX)}8&mUCY^8wjL5J^RO`SDn?Y-JuRfrpts|NbRSZy^b)"
    b")K;I*1k3Dz6o3~jJn)5pCt5PvBVfTd&U~|Ec%{~Dw^72{DIRMdrhSAh(yhf~l`=zGcYh71sCv~HJmTds_hIWz80?B<FKNj+ws7lx"
    b"hS#aC82kJK(sF1MkwrArp5e74(6Hxo3&!Hzr2|Pee&`2ZSw4r#7eCU<LrPi2F=zIGVAf`J>Arm6%W8-6@4h-yOxTl)^5#Efy$Aer"
    b"H?)MWU1_-!Ixs%JYgfSQ37Nb5UH^W?&5amS{gErbrYK4o)_X+C5eCc|>&VIau~&}BsPOW;@R^Xb(@=BWXLr@)2AH22zZ8u$23rqD"
    b"3bgWI<0rNcv|`0mFu{JHm1<ZvWA4mw&`M|URi(!K+^+0d7><W$6ZH}KsSOQvyb{TQ8#(Cn#w)??N^vLDsQ5A|(8@o(3PxNHwE8}2"
    b"_53TOKO;Hg(7^jzO3%<(;u%{xsBOKvncx+Rh-7|I77KT!E1b6>y|i#w)e#{*I6b*53SEuyGAtMFs+csaA+x@Q(jf;vp7fdAbrCO$"
    b"L^VJu*p=tN;h5eMyK>J}AaF8!qUV^GXzxEi?n>&{AyOg0rcy|-Q9<_NBea{zUhf`~V1CY4JaVZ0!Z_#2z=A*Mx4$0KqG2GBMxTwf"
    b"X)JAL=K#uKV^usxiSTzp)<J~HM3&W_jg_YW3FMKmD9B3T2Bls>M+8}!Xb;|)uz<R?Rlbz&8q4spl4VPP@q9j3f>`aSQ=+m_kQMZ<"
    b"<-DFBKGt79PT2s9=BGOPXIizBCz6@&Ctf$Lk|a-PK%~NUg&~kaVjr9@&<<G-{i$@1#}{Q$Md`)|FoLNTCPjAf@8}qJ%Bndza$Se2"
    b"YfHll$v*y!>PzXpWD65<_^2v5`fL!-M^z~p9XCz(PF2bLC5C5xzSS)kI$?-Es47N}Nv3c6;afe}b;k3pQXmDF*>^pvTF_Fi400A#"
    b"1?<sTu=?|@5@f%lzkNi#J({BHpF32QPgr?l``K2B@EHui{VNPkc}n>}JSZz15aXQNX6@}`d8L;q1U*<=aS|e}uCK0?xAG7X|B+Z0"
    b"7h>L{kW(a<tlXny_9U_Bn<&!pS(->JM|`HRWqu^Kp@Ho@Wj+#1kmg0=UOy76@D9uXUn;QHi4*>_AhGrxggr&Ft`bl&1SonSNo==!"
    b"u+z5@o>d~4H*x1Ek7{~WI|J9IoF@MgSN<lIv!?&mlSgqTkrnuyt*s~}GcHt-SjO*4i+;}5qv7Owovg?mhxUq*Fm6vP`#5O98_(8C"
    b"jsa0Ou{i!WnAJ0n+}ZQMtQxS&%R~{FWfV+2Zs1P9tVB~pQ?3NF(#)bd?JofMAVZeFqyDh9@)>0WyD%(KsXP`Uau{1H)oP_Z-iZu|"
    b"eHG`v^);9xUbll`B3(rQtA73bC@>|<imS7I5x{eM%h7rTruZ0o&**E%u=a%E4^MCKA&m55{)rMgr2@;kNXgxK1*V?%KSHqwt3^p("
    b"Bwt8ci!X$T{u&jtSN0LY$x9p*ptYPj3UZ1}3RXM>n!6yVWhlFZODr0V!L_!Tui7q0ny{ec^@hwBC(J%?VNlzz3>Bb3l~?`RQ0Z94"
    b"d~ru`U9V|pF$!Q@6|7_zGzF;rab4RZu!wscsdHVm>`jsqULER>Pu?xD(=D+cN2%BX53#hhev=<lmPUtyB<e7x9B(9_MV)4Ud-sFw"
    b"n9z0dSygHpR#)3f(9ucMmd5N=`DQS)<#vWCNC%nZ#IG?gp_V*X3ek)12*Rp_RD(tx?|I|paHGb`Ee$fSxIR}QgcG{}D^`ThF|6d;"
    b"u&ZdedY@tmyN|GS)MU5>n^)nU*VDrqh6Z1)0zL68n)s?7mMCQy5?^#CJ8|;0{iPkPX{FW#z@KY>yzHGY#L&pBKm2E6Cu*7La%JNV"
    b"jsx_#2;>hOk<BezwxGBw`&snXxiXpARgnp_#im))QZ7(ZQ=+<*I7i#^ZfV~#)>nh|LhPS_Ez8H1Qtf&Wv{#p7jDyb1fVdokr`)M6"
    b"ji})0foElu5w26Em)jw$_=7=R751-aLplxy;I+6W><M*_hlWW(hpr0KR5UxP#?(GNd!ZZ*JoA^a*lsR-*#T@(-Z5y}!$XP{11!r="
    b"Q_X?CBoq8n%{trGfU)XuN6D%`oD$PUx)Y(fUgpsiW>yrE!_&Z<O)K?b%DmoT2%k!7<IvDiNcgv55W19q*GNF_v}Y3ohZg*L>a>_G"
    b"_p7~(;+|V}Qk_Iq_vQMRE|C!0L|muWeXB;RY69pbx=>uH>Dm75bpzvWp72FsZYwaZQV|awuPrDpOp#SYt2Z`RHf>-|f3^ziDyY20"
    b"NNE(`Q4$X^ia&USdYL#h6&X2G#n?<^^(J3r1+A?|oM_T*mW`<7Ezo7Y9bFSJ%yopz!5M*VgB9_&d6>G(lTBJxbR999BTcRYEiQ^|"
    b"T{rTy(hI=*=Y4W;-J=%RP69`IS_wj9JLl&bATDZM)Y$H4cZe(ReY8;kagjEmoOWhQdnK+U+_>vO+`<lrdbSx57pFc7Oh0A{;v&%~"
    b"p$l+`%dm^-uJ-GKxC9&$AD~OoA+9}5Hr>f9Aud_{1k~K;j77=A>N~Pmb#$G~x(6;h#AUinc+X9UOBpTk@GT)OK6Ge+&Xt0=goa~7"
    b"cTo-y7dH%Xm#aT$yS)0NCbUI$G?faKMpy<9L^h3twp^efz|tP0)t%|bS20?9cHlXWL|zKys5P?d(Zg-2AxE9Wj;bW1WdMru<YTl-"
    b"0`M7z7_Dj=RtUMpXxZ=C#=~Dfj8>Kr_EMsd=vEfx9rl@wK(emMnZB3wf(CM`FX<|YWVvV1#Pk|SmIxpYa-IXR*x#_f+P(sd$da(6"
    b"2<%5>F<{%i>L!8RUDBMB1a@=Aup1^kr-u+gwh)(`)+n7l$g)Xr>_kq~B(PHEsJO&)fc3z^oC}5Zw-f@~sTLXxA$9}^bCn<?o*oqe"
    b"l$`+VLgH!FwF8u;lZK&(LjUz>2ST$}ot|o<|AewC0wo*5bAfHU^w&M-P<9J%(69QS?3G!|o=CoR5R^sd=yjtfp={L|6R(;l5f2`}"
    b"GOKz81yGg=I9ko^ZE{X!?RZ8SS2(FfWo4;kZS@des4Q#MR{z@xD(n6Sd-?vJL1oEX#0C)Y{-Uz<Gmz%uoG_w^ae&)-rr-6MXelta"
    b"Ex!*`oXWCg<v`^_eeYvs^xtHlNGdyVpEu%Eeo$H1B^|PQCW^{>&XGpuNo6S!U4)&@@?5lcsyv~UnN-$3Wj#oJq#-KH1GssRRShbO"
    b"V2uA7)j*=MfB$@^vQ>&>hDk4n7~hh;70X|&sO(l&FdCkoR959=Q(X+_QCZGS-J9Dzhj=Iy`1&bPF4~Ns^BQOvEVC1$m9F30$|2qa"
    b"*HM|_PG0v{^W>zq&5Kc$I!qBF54do1cBumyi=JH1<(b7W#3<AWwHPc)T@+)Zr9+mnE5Q+NeF_9y74B?z#z_QwJ)OUK`j~(#9W6{K"
    b"+Y1!d^OVE2w<AMbJ69+E+frV{a8n*i57;diD|%T>Y#zM<O|8^cD1K7AerW1N#0XP!`)H9)k}NGMu3E$nbCT*jlR{4?$0}Du*NWc4"
    b"v3dmnPjw%Q46A4s30?EypA4(^=;O+x2yCZg^<c1q1?|Wt#+k+;;d&c`N?WOYBs0;SI5M$vXz6yH__*EkieY-pp>-L`*Q%)<=sCD7"
    b"Ya7W-OdUo|dP_PBT-Mdh(A%vUGLK#VgVfdRLd@v<zEd94t9VDBMTqedw@+<RyoJi|LjB4nv^{vsHEmzk6N6}CdbK$2xWEYOE5$eT"
    b"dv&jOx{~;@Vduf<Jf#4;A+and>2>r(SDLNxfb>UrZ8?_=V}z9xsU+cSQ&l4Y6YEjR#$}k>qwkY}9L8K8lQ-*Hm-6X3%2k@qUN<YJ"
    b"6^e}m0zg$gs7}x2kp#7}U&iIb80gCqwhcb!@0;018?h~8MQVxX%NOQo(1@0Z0@(kNFARRetgs$xwYLiOEH<b8I$U`y;QQ&B@hjA-"
    b"c49G@ufr8PuH8q7u=dAVQDfE`n+DR9ndpGdQMK2T02VP3X0(+_%RJ!i$d0mbMxLbeS4t(wosAEg)&M#RG0cbC1pbP?-fnUfaP{M_"
    b"K(KmH2lQ9$s)!l@bA83Gq*m~5WW1U?V&Oct+?@RL#9!$b@VVUmid~7@7yyI)B8PFABeh-$Q8}R#Vl|ICf1V}Qo@DmvlKi}0v+I%5"
    b"6_D_Qz~bmWNOH#`u#J^Ya<TfFUH|!k?7z3CEQd1~D7%H;sL{C}lVujd9eaaF3czBUJ$m%NX4ijy2LKjtX}!<BCIHI-gd=X6UuoAO"
    b"^{CM8*%QDv_fXMmeIJ0u3)*WIX$OGC*1*2^OB^P7X3_OE%HywxWr1yTKaanvESRj~alUR>ir!D=huKH<2WL6G#65C<l|f9I-IW65"
    b"L$ZaoR^Gf1$zGDTaQOuFRR-~|e~XV_)NYN~i>t<!Kp7_ZHO4tI#G>u&G$e=7+D>RozAj+p=aJ<MTOewQWaZw|(PfTk3%&{@;}A^7"
    b"OnoL<267GIW}rHN5z=GMg{?eJyATzz&50IMKv1DJ0Y^)O0fTPoW3j*MMoE<C5_8bFO#RmbwGDvUI3$+`YU$l9!cgl2wf6oET(SAJ"
    b"q1=UAW=TJ!J7U?}vnqeF#0-Af(PiE1)<%1&vG40=rH_%h>(10%fm)uhu-33N@`T-JT$t{T@?{V+31OX%zYHo%W)WhjR)0`gdoD2{"
    b"D#1Rr=b?<&9(iM*q_7*e{ZXXeXLWU8n3Z`#uEKy6lB^dmd};HTJl1~13or7y$@U3L=)%~GxDnY(+GIKU630)P<v599>FZR6?|AXT"
    b"|9nYNvYXeo^0Qc)OfA{b_u4OC7@a*Yw>=8W`_ARvGB%ogVUirWo@S52!cl+&B`yH+g*m)moH^~eU&&P<^lpS=MFGQ@0``cec?Yx1"
    b"xRJX?oU6NE4=IJ4^z8n?Y^M;CRET)*0JF#iE~y>;xnCP|KDth3{{dl%^1#M0+Jmt4C88oNAA}`0m+jH+UzqTq5Ui1();<XP`^TMs"
    b"E&)MU-Fh1})|VVSh`iN=;wxHhNcu*|0RzI)+JycknxKKOJXOeipK-S^o3u4{DWd6T(JE?)o;G%hR*6m_o-V3aSwROHrhRIp2`gj("
    b"O@s8j56d#SE!=i1u`GKg9w~XfipzqAIQWM6t-E?<q4+xCM0YOBeK!=t`?+0_?e@r%RYfaCZv_1Hb+n?yXQ2+4le=B@XCH?PGPkm^"
    b"<}#0FYsy#c>95+^Sadx;xM7<tABR0yX)#WW2VyylZbGx&CX0!jR6Z8(7cmTo#1@qGtRyo|g$kU{B+HsXTw5|%cHl=TYSot+N3(^p"
    b"!X3(cN3*1wZVewFnzg@0?U{Zl3eDP133);YtQ^f&$+%*k;b@j8Kf3vS)<d(33MAfbd}x-PqJ|uaW+{h3H4`z%O{IV+LPpd*D|7g-"
    b"p&+_Slq9Sr_fcN*=8<i$u#v0il}d106Qg%kP22;UP(H*JUrdBDl_k*-t3Dmx8jc$~9k^T`SLu!Z?oW^ckN<PN3Rio+;A3xLgoE+Y"
    b"Zw;S|+<vl(7ts)8uzn%La5q}yNNxJztYtb&N$mV+?M0IpF?&vH0YjX2B1Kne{OrrgAq!MG$WOOjBl^)Go<0t|IL}J|T(b<!NCS)S"
    b"0@or6V(;C4q!1$}g$sR+t=P_c%ZoxO#23-(4_b@=79@0M(pr>69B+~|FCGbYdS*)hSS<s!BN`q27U3U&A*4~tBp!4TQ>l70lUO1U"
    b"6~(+vVqr_-UutF&tCAAwNzz<(4)zn#!lJq8m<ZRJCDASUuIy%_rv`M}G^#`2`*Mqk9%rl)!NKhDQPPhS3COTpCYy+OZ+m9j>J3vj"
    b")H_>QP80|3;T93GTORvdLD8jIF;+DhM9X;SwgS|#ao>k-i9F*?KVO<Lda}(3y*_mN<0|kj*x`m;vIHBUb&+a7MlDUHgC<np?`tAM"
    b"WWGI?Tn*NwqGXIaPK2`3xh*eClp}N%spDqh@a({MON+(b+THK=2f-b$|2ozN_;w<UC?9q5!{usk%cWS<_1Oe9B0*x^jKN;fLwC@l"
    b"cYM!Jp6~Pof?9n`3C=x0Ei^PGaqgh-(w+-3cY~KR3?R7ZCeEc2s4}W(FQV8MuEIW#!BOTBlWD$a1e`w*F9H0FxMnmMHwEF^Gk`YT"
    b"5CXFOC)gJRn@Y$bRh~KrZwRuKAFYhO6ZeUhI&~G12$0RM3^<7Pv$riW#d*gtw`14w%?qL+yZkou*J$Ymmmns!O-f403H>IAlk-aK"
    b"@u-iZkxQf{6y#Te;W`v<@7w6BC_+@C#3kI|!-|Bag{QShI!1H`>h|OU2r(xvjET%}(&kIp0n5RPKU|((<k(C{ec{x8oO~?L`xp-!"
    b"dm)?c*|d(ZA16Fl{nWNjXI`-qkcbs@F0QUvo(&Wa`t{3}jcFzdvFS-+ZoB13&RcdI;$pj{N%{J?E$}Zd?5f0b1pOThTIB}yi8a|F"
    b"Y7IaO=(Pa=VJw{pteV@d0m4=6l>Ro4!w?WIM|(`d0ZI^Ig{&{qg8fhl5ysPig&(b7PmIf?M*3x~7hqh*v@C|6c&Yl>gH@J>*TA@B"
    b"e{y%v$Q(umq=`O0y1=+1X>vG*=a#t$MFK%9wUdP?kLZL{_v_kHWBElQG^<8e>UZ?m6q@DjrjPHYy%y*{b;*^0wd95t#S7F7Am&Pz"
    b"(7ik4g^n=+M=a&8IAAT@Q<f+X9);Fo0_M4Pg4L>r`ie0<R=ZEM+l$nqOf2o=w9M@|3;5D^^`vAwGTjto7c;8%L!9Y{X~`TU-EU_z"
    b"tY)AP@cNoz*>rVomKvD0Gn!&o;rbYRMl5BGt?L=Ij%f=4E5#>2o>~HyVo`mVwsBe<p0ewh)=pk!M#vVJR@ItRhI$Dtn3m~`A{Tmi"
    b"Z5t0c$`docSe3bme4f`92LPJ6lGv795xXC?odVk~wDXF0nh)FBje)-QS!?C@;GsSe+aefYtvrEkmG95lVP#w~mJp8WJ+Q416*hvj"
    b")-Jrouo*Yf^5A3KPxe+Hfo*SBh`Bc!FNwd=pf}gB!ErB#73#%Zj6^uZK$LRb0?WqD_ImavZLbPgQ}+(Rgf1a)j7viKx(=!rvIzno"
    b"x+g0N<3j7n<EV*oY1gUCRhYuKBFsA;q}=;#2r+t{hjHzqAQH1n=9w7RbDZmbam75A7}eUp%@$bOV2}XFL3CzZaaYCy{Zk2X?E~Wb"
    b"Mv3Mor?`k$j=H{YQrtn`36E#*z1i~rE18WQw126JC~dYC-6a|S33lm8B(d02R|R&zTU1yVA3o;bNMLfTix4MbnjPxejuS4v+yu6D"
    b";9--Y^vW7gw~2GH<J$ps4|dKIMfNIw&?@L-b0J<Oo{-HE(ZF^gVKZn0)K=4YD@y{_3U~JJp~75LQG|OtRR--Gav-Jvmf$TDOB7<Z"
    b"75AN@urD7xV{d<IM|Lu*azZm7_O*XN#}mE0?#~s-qowvv*WzsL{Fy#5Do)ETPYpgm8Qsd4rp$#xg86tLxE)~b9X>S^2*!N^XIznh"
    b"%<W5I0Vc}`N>-dQ&wN&o8Xy=;sU&qSa1sa}blU(6#>|S^&V4@h{Hh6p|Ni+Wv>=rnhnwF9z)@s}z2)AoT6~wMB)j4LHBN#VdJJ(M"
    b"@kvs5!VK+28k(V!=`8=n2@<^32V)PC$TntL$^;a}i7Tv?r)<j>p62fR#UqVCQ5;J0Vu4`fc|)_7lOUMmEp>#EZRho~jE`w5d}iD|"
    b"@H&m=N>YJfz&XkSZ@Ll)#!G=1ocy5x!PMhvg6<Yefnbu~lwp6fewGB*t~_WD$6+Kol_o_|a2joya#D!tzzGn15tLw>nC=@!JHk_*"
    b"9*Y%-w|W-Jm5!sNh1PyD#22r@jJ8=0gPf-bp-5Y8M`KN9o(ERRRm<(ph3N5`FkYS^cCpaYbOZ8slsg=21B!xg)%H?VRPf<j`+$q;"
    b"?gQUqnn2A?ba2EHBgG)(pL;Rzt?f6sa5~LQnN-}>(lo;?s%lvxPDs#pOWmaireaUs3N#R!#fEW|8Sl#6>n2PNeKS@STNM5%?2D_e"
    b"=n<<PSyGXZghkm>@wb|sRjO0w^WzFh0U%p&Mj?dXU*sr6%I?qr{ydv4vpqD0F^-kZ7Rt_0J!5-iv;FHsCW?YlqwNbRJo5hFNIB+$"
    b"q=zMpvHkz&A7iR*lARK-)*k+)?1gl%03>7@69rEU(W=2RdGs#31-BHk<<VavDR>gpG}W?rz}63yFE0-nNhwvlGaGRJm(f;0V~l6C"
    b"#TH~MbwO~q9{t5HM4`-WcmFJx-NdQXnEOC~*?w|1oT>0v`0=rW6;pwvqtIXW$oBD#8KIj_dJke)m1uq8$BWE%R=xGgW$|v=r5ioP"
    b"BE8h{kQvjm6j#;nWJ0-c{CwfZ$RdiSohwl<J7b;oycfe!uWg@j_p?tdU-)rT2ng98B~fq3r9sh`*W9?*mQdM_l`*KCJTV<<DXQ`H"
    b"g&*6JD-HbWFZ|d`j7WmqkM!EUglnDT?EM8D|N6%=yi~~~dWglva7nbrlHF=%6&E&u%3qDax91$Q?Np}N9$(J!uU|sWF%Jx&aJq{d"
    b"GE6$Il%$_n7ovV7@~toDm<Y`wnPG|aF(gf#CSX;qeOMQGca&C=ShuP?o>H)wlCbo1Sf-yKa^=Kzxg*qR8t(!A^WsM05nd2aIz|+X"
    b"052MQUAA9*iXN{;6p9Tu9n0Zq-q%+urG7<<n$8sxl#?oTlj0(&V_&hn-$)b})y1TlGro<$va(2EVvkyr*jA-6Om#~8*H~51mSHgQ"
    b">s%C<n~QqM=nr#>Yj6D~LFGQTEmn8>&})QhE9&^ypCM%1IH1^bz^l%MZ0!<nsK;(pwW4xD2Sc;P`P{bj)3CRX_;Mhwil^3>eGqQj"
    b"D`!N!DGqTb!?c;1!_6Q5OD>-u5SKL`X~zCyjn!gKNKOFOCNbKO=&P>};&K7%p%E>l>XyBnW>3qO*RC>VsNhP&DO?wPOa67Zc*J$d"
    b"F^4Jd9J1M#49^P*I2n+~V~zy`^}u-MTA@0|d-qE<MoC43#r~0LtmK&$+79>D9@3EDY%kLo=t)p%jer7yUc{1}lEmQO49?|n<;flP"
    b"Rrzgsd3J25ZGE7Z3Y|g*><4;(eTg=irN3Z|z_5T`771xQ<1=KGN<=!aBuW9iNtV$B+@-W6y+l`5yd~=+y)4I?xWuo8^n%IA*ACm4"
    b"NH1$nC&Obs(o5+FW9D=S6UMN(VtGVG%`L}Al)m(V-2K^d32#Kaf1-&}^cR0Cq-*aV*~bLt943{|mfJusQ-0Q(wp>;y2CdN*E+AZ$"
    b"rp4{K9}w<`Y4(Z%s=IPKn)E)xed$10`NOIjc|iD|A9oZL!8mgUadB5J@uPN=?ec&yx){5~;O;$vFq=GF;|YVD2-^+C=6HomTtpbz"
    b";bz(&7?;sKQvA|?G|7@0ZL5)YG6nr*{~J3QXTP{U%l=}H$zkjxhu<>f(guJd-8WATewiDSKj2))!7p-IrUds#ku3iTQ`~)qT*}wD"
    b"-~zEql8F$T^>IA#i+hVg&>!HJ`~=b=e2X)*DrsUnUd%CeKH?Nk{5p2w(NHo@c`?WKRu=3`?KyI(<vT!+&y&miYjPm0iFqlP>_rSO"
    b"IWIB~oF!`nt?hcGP!Kl9GvzXc;aXhlC;7#=R{D8uvlHhXKB3^2ZpyVchxo*r<d-#bKrIsAVrZWjC~WuG=SO}wbzC)q?VS7$rhfdL"
    b"@zd_Fc_F0ukN3<l!`PXHJd}BW_&Y&tl_D3tVSGvYG9m@C0#$5QMn;(lUbigD20|l8;##7FsWy}bI_YdxbU!e~|DodJP{EI|C$q2+"
    b"Y^TkXe~+%gMcR8(LT)K&6$@NGk)7Z!^@yFc&AQ)KH8wl#yJYcTalsG}ov{u$sW++*=}J9;;mhTZ%moSZMa2}$ER+{UU>{~HVWict"
    b"u;}!hjkHi+LSkSo?NMHwwy3e<qjgj6pxlT<WKv#s&?Ggw_}$}@)nCHY@VvO>PTk!Ot(!P6O$~M%M;ffkW^Mb=ecA&>F@Ypgn+Hdf"
    b"c!>T^RFz~Q-&a7ZdPJaGU|VdJ_*nR~og*LR5ifGkB19SbtL63)b|qM%M=5T_6zttY-@wQ5S$D~nCcyOzTArRAABD&8U+y+~FZ<)a"
    b"_MT(Foh!ctu4G;Wo#{z?aqr=g81*yivH<mz2dJo4G`2*-Hn10SvDo_gk-x0fEjE*ay{fokGdI8LT71xR*RT)!aQ|Hl?$h1j(^U}{"
    b"O3UfJqNIzGW_tqCb*bDbP~{|c9NTtH)@O^dKtLM-jd*95S2QYohf_A;T46iWA4F}a-9A3pFDkB8Dv?L@Xab4+l(V@Db;zQkW%@{&"
    b"=y{J|hNH?(Uktd^uwIZRG)^QtsvW5=ITCyNc_)_@b)7olY`Gs1eF!K807g3~LF$cm+kyK8w~8CUPzJN{*TgN<&<o8yeH&~)ZlYcS"
    b"dhD~JHZ&fs^44yiL7^t)I5nBD(|sOKnwUc|+HWJ4eq6<{Dv1eKdUqKdAqObIaEaFK6uwh@;7;BC2gfxaV8rhAklRTZ(dc0);-rGA"
    b"1@g8dm;I`bjcbWa-yV6(wi2T}+!2h)k%Z*{9aV8<nCPq~awuo~JrteA#il);HyxAcekB+k#U-gt<)8Eyv2CB3%S_k^(to<EM*4gi"
    b"u-ktv9vaSW5mE8hPTT(`wt<_o0P3deHeXaT{4$86=VK_CnPvgTIdx{itaMwe#Q;%TF(kj3(W@)>?Rh07?^V5kUk0MT)I}mQs;)_)"
    b"B!WXHzo7eRMCM<1#Ee)y_)%OJ5gT3uPxt89*sG!fwi}Rvy4C$Os4hl8UADuUMAI0IcjkGpezi*b&mwA##9K;T-OA7bl-vo-nf%EJ"
    b"`DM;LRgsWXw`vTJjA*<PTHbb?(EB`hF6@Hz1-D0e5c5!9IOiWN0M!>`&hW>Fyx4QW1DfyH_20vu%a)u-M<RZL0bfu)3#C`k(q=;{"
    b"CfyO9t_uUU|45#8alZ@<n5I|SKfK}s;EUFctpDj66uqg^Xb-}Y^j)@`ERw(NlJf`#`E@B?0NU2)*R{tjt&CpF4FaYP$KKP{5&<_j"
    b"YxRg@7_h>`yO)tW1jge<^kS@$I`xyuI>XV6hiTHJSjPu}x3ulo7Xm?G<$*CND-Qx=ZswqT9|T6?y2;TC2<)0Kgf!2qtLdAaFxvC#"
    b"M#F_~O4F-LdCB@9FnUyc<trdC@ycXVdMN<gG6I0vw|b%q5LhWG&1t!qFSAjJ$9gbd9)FkQx1P)wStQ~`XUkWSb{y$F-qe{dO)Dd6"
    b"HN<=gfw?TG`T{Gy+P}RzRvjUzpq78q9-v~M2h*tg7;u@2KAy>dQ5KOy>-JbNU^W?cQ}2vdwlxu8=9kM-M`a^%u*Y{?6a%*FvtM?C"
    b"0proegVHiyS@Z+-q>hd-U<N&ewQ0Wr1Lhr~_T+^tL&c?-UcrFrBvfr=GGJU;a2odzvm0g@cbdDomcw<TzuF2ajP(%HC|Qz`B&7}6"
    b"#Wjs6a3utW4?y7=WdsD~c)qDzTFHPh5;VyrBO+N4QxaQ>^U}%7hh5QlUYC111FqUsaw;kTd?y^0Co&K5{|S5*0K!(k2k`xQKRWT%"
    b"qR*tqZLglm!H2Ybuj9zKOGXVfyNP_SXB=#o>Vtg2B2#o}X1Fp6P%{7gTi9!B@)La??(5wO&O-5f68bWNQ16{vknMnk&lTu=B9qy!"
    b"9wd5<<eP_Aiuuy@wUuqwlldMs+H+2SR$q*p+^ubV0nB7@hJQJkFZ&{-1g;zx^R+$R1>M&3F<;f&+h#1garvE$kJW^i%s0dwgN^EZ"
    b"(3kBs;yXVa0)3BaRB)|C05cajonBKa%jCdzYMRpMdC;^tu&ok&aDnb^heKX3guw2P$AP=TB`4m`mK?Y@HF8crw2A}&{qvmz6B#xT"
    b"M7jU85Fyd^JgB872Ub{^!e5+y3IlHxZ%keN+ZejCtLUonZb5w&tB8Scl&I0&=vPP-P()(7eK~|G;HQ_9kQd`MVY<slhncuc5ITC@"
    b"Ok9>{bdu+Kzdl^Mf_vT~p153D#TF?9&+fZWYjDJfKVFH;)a{Wl9{g7GA958L&i03Nmut(LZ?2bW2+$mOb-@8(ArS*69LLIJxx-_T"
    b"1345|I|Sdf)a;R!wdBTu7d$%8J}kf-Pl)XS3V>iF;Fs6x%|bw5vThU=cD%M+(3e32hZBzzyk5FN4iBl8C;Y$MMm*}`h;tR4?e#pP"
    b"q}BH_hvVtyjjtfzj&bn<Q9k6`rT*G29J}Nv*}p?S7Jg&Iv2g7vzsU+OF2Y!33J5JCZ@KF_7tUOfx6E<nXd|XYSQMCHpaMo5G9!j1"
    b"n;J)^o5^9mG}GF8lmzr5_Ov6XEgKY(r)ihL#y||a<A8+AjiCs+ACVPY^cN8vcviGciVWKpiHR{Q?|i+sv;}*iRe4d(fY-*LAm(@?"
    b"!;o~=|BQ5Ql38%gF-PeyY<Y0k-5g*$0|qYG2`!4o#DMLeR1zb@3ZVdId!|kNFfmbbF07T8B%=scMuRzN=;qd0FIkx!Nc&t#bLuZe"
    b"x$vmcVANmpQhY&`3n?Oe1%Z(iAVOdL{+||L-s&?VI(T<=Qy}<O*zgB|0e9@oBK^_}a2r+A<S0dc_NJKz$vi`kd?)Pk04q|u*Vlcm"
    b"xSiCgU1n6&i3?*K;1Inch|#$)4+Z=j`<3F-;7#qu%y$+Cu;RA-6@3n19FF*a%9p^5_km=i6-`4*V4hWB0(OzSPF%3ql>%n|z`{h7"
    b"V|7i|FDy(ji7j>|wG3ckjhmQ11YrdWd*By7fcvm8u@A(FwMbD03scHCS%V|ExTqVrUa5A%B+K}AX+uqM>iMwn?|)3vl#;?O^(XVg"
    b"!i){5YltgM{kKIeZ}jAj$Aw8>BMyu-{>O!X{}%P%0&yW=0aW3_I6zyku9S1TFR7DCF&r;%8HB(`+`_RbE{s}yC~opc|1HmNJ)X~F"
    b"z|`8x`5j(s7%(Jt5!M$T;8g?=gy8pQ?IowFha^Z)nCv{LFySj%e~W%ZQG0v*XusvKdqEx_C#I|jnz-8I#FsmV2=;iJI4Bp~cTAnK"
    b"{dTw)!=ckiPJBAm-W^rh$BD^eB=|kuz943B05+Yt2H;S%&=aoG9M-tom%Y1G-TiT5Bx&r2_76^sC<nw}`g8mK{xighE8fiZnO!S#"
    b"T-&Xoz)qZOJN+ZpJHvD5smyc<?Xph15;aLM5~GMD{HkcBn&j%WrLU8nF{p;p+56Ssa%v;Ras8;jWkQAUC#f@k14X5>e9y;;HO8VS"
    b"D$|yEFfdmn4fIF-EdsrUgg=eFI$<5$c6Gk?TbwSa+<IDv$%RMrQJDMR#Kce~PEjj<DVTVv!v=Z6NKA}Zx9W7<5)*TJCo??%1UNC)"
    b"eCms5`8Y8{5%#N*!mjRHa<K7AxnD+{7&l1wQ{PHX%y6E?x<>_}bK+%B9Hwc(r<aD7_BoeKTNNk%{iUN=cH+$I&VLCfZiH90yW3|7"
    b"Mqx^fQ<U(6iE$NRr;kE&#WE9cgu!w?Ow7~JTc)CvRh*b@`B49Jd7Ri5Y24bo?N^8^OAJ}nQE7Wzl<NchaUT;_f9q7I<YU4lEi+L)"
    b"CmhCN!uD{GtTDs`x)(_*!N%xUy8~dEZ>Wm+VwqujxR&?pz9k)o=wA|le>j3!^-tz3H~{|r<8=14r;&Xeu~fJtnBuInGGtZ&SQcqM"
    b"kLa|8RyADq#2VKh0GQnqIYT2lWu>z~xWFHHUM@2-PHbiUha>os#x){eTLf59`n?Ae2ktCf8rQYsV!)Iwk<#v=cFus$Ww%PW_Q!xp"
    b"oIzr_zp7i?baqT!(f{YXmxb#307$%-^A$-1fk?%B6(_{-tA9pchD7)_AMb^Mw?~e<Qf0k|%0FRwN&qfw%X`{-3(jKB;(fke+pYXA"
    b"d|E9NmleK3MXP`0;{>;-YpQ>l%R?Hr++zWJuf!20^6&+GX_28zV~hm8yn&lhUjLlFTS5JIj~^k-7;~ZO&*@9p2XE^bUmY&#CbT9;"
    b"{H%Cy<LQqlYW?87m&aNQg`=Fl3?JUlLK0NaXeU*L^)5yvGwRDVJfyaOK;Oue9;na>iQ+BoAL~Vd#YO3F>70rh<cXA}3c|mOn0Atr"
    b"YvNxS)D_nnUqa(#=Rp~7XA<GA>F&MhH9oM>z`ZYm8HbTZkmK>+K}kd*nmNLctDqpwawsnMPX{lBeUV)v{!8y7qT%)x;Z{X8)@;3<"
    b"uu&9SEt_$1wo_?=v%5e3OKLpcq|jo<pb!r-HLs8Vl0~g@-}Csd>pi2%(D`p;tH*q1C;#PD^SF!0&e9dWgtOxp63R@}@!6h382ER~"
    b"cw1Xd{0oj&hfo&i9zVeJ7X3Xze-VKK5Zik6*RBs9WC5`>T9lyYj`a1CeTI~9d8?FIFXI^EzO!VP03cQxwqNsQGAo}Qbw_)~UW6+x"
    b"4{2K)dJ1)}A8}QfOE_U;kM?n03`h2$SZ+~q7w@2orH6$}V0WNAY58;(*d-uTM#9&uTUCA9b~%siQX78BIapt_E<sBk!2ihZkB`}#"
    b"b+0$;Qs6=V1f}(UHbYyDBbSoG^yq?<8O&GLxDIu4Fb`J$ZiF!RSyecRio)S;D_)nlV!X!n#-Vm`;rpY0M)McjoPCqq%9uueGB>^E"
    b";HWEyY|gI1vr{frr09q|@PLUBZeYeU!zXuJB)lFMY-s$`)oe6s3euD`$)K1GgU2v4JthgU*v>9Q<Jcb?;u}tLE}o(7m#TqDL}FyU"
    b"Gq%EOzegm^ayn5(4weYtok-b-w|C<&i#u5DcH9H}J<(CE0&F7NN#pTLa4U$0#Q>3&b6fToSAx=+3H+p$6Q@JQv*UW1Z?RY^Q}_Ba"
    b"P$hMngX@UOHBJtA8pxczZggzi3HBKtBx@df*Zh(u(u8p28TMOZPl?~!&AY$^c$snWI6U!B8J=9uZY;fyhAAMCiVhK@+j|$=X76FG"
    b"KIm$8fTIO{?(C};-bD$bY?+xc&Ilnk^BIrWV$;|~ofN3y7W76|d{u9U8zAgb<~7)!Sx?9DP;mjn<Ac>fRj8QTl>7w0df6K??iKM!"
    b"e9RQJOBuJEl_)qGZ{VOS()Z+S+ep#3bH$1FxlS(NR+S?wq&M6G&KR(hEdQB%vF1!hO*hh>k^GXetCZmrHM_KMYvIxD9e@|9l5#^l"
    b"PI~jqwzmS_ooUQP{dUaQZ=^Bf3$tH_7%i-{nCjRRv>Ka<Q2;_!hMGXTP2CGJX`Upz2(u3*-P%YK#f(f25uZ;D#CmBvLNIr{-j*=>"
    b"%b<O_U<a&gXI2F5>^1Zy$i@a++ozyA&2C~WiFgVkh*aA$bj=L-MuJ{u`cgQI1icFO?b5jG57Xcc6Ei|veG>`UaOJ}>^*MVP39(@L"
    b"8zgMYMw1;$O>B!y5RJS~)*@1QNjC1+iZCsvm_u>kO-x&K?xig!F|F-`1hHSF^5L^TGT0}kRr?iN^qZKrkU+S)7peG8OWrS^;t11{"
    b"i>spQ5ttTBCz*NvE~@1MTvc4)M4ts)f9xD1FzzNkrz4Y0FE0fVvTfWj^YRWf_J=#cuJ+Wo?D!TtPBZZ(knIN8on9?{yp};=R~@ax"
    b"JzWC3cz`JQaPldzONK)8yMpZ*>klh=$qZ(ehN>Azf?V9{d`}IKJB6k3k~}jn;jf&!-2rUtpWRmzX`S~5FgZr%OrF9HkPFP>jdZi6"
    b"NUrJt?1E`QatZTg9}=%t{(LTs5uQPjTORiIoV{6#%V|hiA~VVD#b7(!;U{w2$TKVVg)mPow>Q$rA-D1sW5d`bnXEW1QS-bT;mqA$"
    b"X4vIaJ^^Y8zSBd(mvlhwRY(l`1?S}~orDupq!3-sa9YHBuqE`N$!RgjDwwvV#r8iqE&Y9rWqi6WF55XT^1P29$H@;1B>l?NF9wBW"
    b"T63G18J!@i|NaX543WI5+sh9kAl0xzzi?*z7$=@PRz9Cl3#r<}nAu>oU<j!$#i*bnzYnQa>bHrnIf+zRX4g@)ULw`iwXYzUZw68&"
    b"LG-GLV`R%MG763dD;>rlRpRVff43uHAyvZsu-baS=k^K!l11<pJB$U|b69aL;?|KJA1V2*+F5ms!ZKVrGUf?tj{>G&9@Biz?=P@I"
    b"(TY(@jI=<qo7w_<A<Or9Lb9C&n4W@`)?6k|wA|Rm?M1>+Jn-CPw&-uCnscSUAV)Wm?605iNS1xwLCmnznmZ*t*^IBBHCNfYp__Y5"
    b"_DCbnNjO8A?~>5KK_~-H3T&yacI&kmZE;l#a`_e3Tzj53o;;l7pEVaEONx}gRxm$Rk4=uX@=;sVAGV|M`J_`@1X<MKc*YvkmQm_a"
    b"u6+w?tDrwJv7BEzwM8&ge6dbyO92$^I@e7>^5!bpM@N(lX;x_{WWq<W^5%}JEY3ZiH@B%1_l_{<obAVB1Wk?|!LJ;(sM@m4Vs_bf"
    b"O$h0la`sth-+~~K+~GhGO3OBghgGmv*>!CtoIo=d%*d{b@qQ~rLk|kI;M#qL8id-j_Hvp@z&L1NN9HvD`lU^A^+ad%8K72T25>K)"
    b"T~Ax)&`u4(MCu{Jt2zVwTkORReMH!NnY4n*GIkmcLSuWul&RsP0B@&3RF#}H47{wjYB2D`26}O67qM;VjSK>zTZ{>lb9#4ltMemr"
    b"0X&`~Xf922STjrfcpL_{v|+<;_todx8%mwT@JxO2U4mcOM;G63U4{9mL>9ZnOrI}KC)?e$`IYHXdkzjSVZ~8zF3S<es~zMIY)ds5"
    b"oVA7-)%JaphZb9p8YqzmD~bYYE_*mxDZedjb@Ycu`7Hyht1ZV}@q3X|vd!#v4wxCq%#MC4k9A}YF$rcUK<MhI0aO=JyR=~s85+{h"
    b"3nW9@Qdj-q=e-P$$qQZS=jA!bIfy;<|K;5k+uBh&r{rc_6`Cf+;NGz<DG^E>89%+dY~+zZ+@HzKH1I&6LYJ)F77byAQrGn*H=`n^"
    b"W3tq*B^T)@c3^LCcShUcJiNyIK6}S_?s8j%g;R|7@*v|zoIhG}abfVyKT?_%u~()-(%Xw^rUnHqP`GN#{jnA858F-x7nw|~_>%!*"
    b"=<2)dHMM=g&4r>3@(Z1uai~FCbhF~hqnyd0Ap{^(oBKcC1tCD!LPY9(?Yf97Mbd6MgMpQcXOyHY5AD)|$OE{>)K_Tt_df>h7N%!a"
    b"6SRkRX#}INdPIqu&@LJkTS|J%fM)Vj7%Uc=%>#jgb{U$g!LUBdFUo_d68iIbeo687o?B;@w#Koe>bk%_A8=K9&4oIY<h|<cVB2>h"
    b"R$6`4^4h@V*T;M9@?*al=1zF8(v9sM%SoAd??NqXpZm$Lsf&u|e#B@90W*8!@fUBEBo*BH3r*X2#^9!yROWgCciSI@OYr1f>oW#V"
    b"{FL_LW;8Uw7wEEGxskvZaWiI}z0)j=@|Dvq$)@W8UoaaSFg&nKV<??RUWr{P;jT6+AfO1htS&*I+N{Uk&*3f;O~O{9*U;fE2}K15"
    b"eS2{C*GmTO3bG@`JOR}z(*)`Dh)zqmOH8gkq(htQaCcNma58C5a2LQqyhSoa;BJ@ZYG)^$DtFnzBA<`eRkA%NgRE?i2@`N(5iI?T"
    b"A12_<Ba8*8Jh+S1b&=d1rcEYNd&;Jo0JSSi0{sg+qx*QTrhhox!;dN=K}chb98LA|0@{FcVNeADH>`3@?8ZxgCP<8}O<Vmrg}IMx"
    b"WxSzjX%f&KRWabW@UQXYAo9Uh`X8WJnzxk!zD-ld!?t(DoDfjlNp-};9wodQI<hCBnkC-w>12tFxR!qvhk-_&4}QsDWpWg=09=lE"
    b">jxEP{!5->L_5;fi%xl<%iFK5_xG3N%fR1Hs@+G08444|9FIBs2>y_kf%z^2!0kSyaiA)6EiP(}uMQ7zX4FZA$wKDlyk33gP`In}"
    b"hE2dT4<iS@oVNmsD<zt3k1Sm?p)i_0!YEq?h07>Rt|XiI=(-aW9<uDPF24R=G!h6lB4{e0@KW2@jfh`CVb0Iw@q2TXLt*MUJH3xB"
    b"p>QK!x2a>gJSf~452(TXgTgEuh!k3waf>!~%rEVT6quC*j22U5!hvTi`P^4AAh!9cFDAMY5kwS1eM}g%gU)<KJAk@+Cq#z2f^aPh"
    b"0nhjU{cBw{9GO}#+>4r?%|;s!_cmA9#*Gf{C7%>;MTS)~KO@QymC3Hp@q0BsX7IK?0IV9*<9oWH!ZCGb#q`wya1pF5^M~PAV}Es*"
    b"CEO)R6{A4ZVaVTGWSiKrAyB^?4g_B9^Y^m(uS$}5{@%GHO9=6v0C1y4r`HzWba;}Ho^vv@879myVIY_dKni$jl=9sE2=M;>HVF3)"
    b"*d-8tJ={xn-@*;BAMT}XnW&*8z?vKr(04~LIpJPpfjslaPkZko3GIeB65NZLhSh(+6lYrQ*o;KW2wq;;7p&A1AJwlrl(4UvZn9kM"
    b"EbRRY5Xt0GIbp=Mo!75BRPZxPc)($~lw2aTU*%;llT%^8bNeV?{kllQd23y*<}jDu0MZpA{<QEUAit`fFQ2*KPNOI%7%fK{G|a3S"
    b"A*^t^i))Ilc71f$Hm0~^XIAH;Lf9$=OP_1=XEbJw6)iD>xun?IH5|KF%?c|bGNsf%nEThjH_W`U($x?R0&@wk=Fym#mP|9WVLHt{"
    b"FE7Z3+VQaDs(Jv~<H~kmMotu;+b0#OC3$(#tZrEzZ_?b3%$PN1#J9n~NGwso`UiOJ*3*3!fzQA?H2$O9&}b}q5|L0WKiv!GGSpru"
    b"%pT5FYd3SGQ`5R@E0A{j(Z8<fW;zK;m|p!^ch%3*VgusQ&1@zyYCr2PO*lm7p8F8*l5%^-tq0*{Z_W-aDqPgDi$)2c`&oCX87x_a"
    b"BEYNI+m@RrS$C02VYLh9tDI);I*8n7-Tm>=drtF|aTnkGtTKx&*I;zbKgq(T$6F>pMvRCE36WWmx!h!dEm#I+Q(FYg;koR@$BD3P"
    b"{Q(^Mqh*4TW+(K_-k;$S%WTB$iN@rQb*Ki+Wvbc;^YMtrOIuh0-A41Ns=EkhL~QQ!C8QR}(;2jk0JRN~LRVjo<{*S}$d|)pP-Bok"
    b"UT}uGKh&X^(%Fr&NW}A)ErdD+PUNfe7{lv<@$p6tJ-O+F>`5Je0|Ik&zVvvEkm^E#nf-3*`Q0v$ZsbDg7g4_b1G17D_1I%;enO&|"
    b"?I$w~x#I;IS}=wtfbdvmNSsJL(U?uWwCFu@BdBL#cg0Qqs&Z|2#n66k&y?~28`9~i=e?eT3{b^{q6&(Z(a2~E7_@h<<g*2uUdYaD"
    b"*MAi3u_9?E5$L!>S8oE3onHKbtN7%}wXHQbB9&PhY(*iaa_j)Ml1??nTli>H`7j&QiMzxt#(TLR@7Vv*AKz^HI7}Zf*m383W0qwf"
    b"DmQ@d7n_bxgVhx(?G?V{R1(6)lh?hy%J|$W_l%xg0fKqeF6=v0<Zn%yIMPz0b+=cd2We>n!L&$hzR0$bUf51a|J36+4<gOt@pqkJ"
    b"EZb1qjmMo%nFbSmyaLsY!vIVfCYdw1^%i_y6cgXWQbW=+ZCN~onlImYf>m)pdGGzFFOWT<f-`(`5MzRn?G3|@qpKeBtBxBv;#-nm"
    b"J1SAav;D*b`K_255P<md!Ptb;t!+V%zk~2#wzSwC?PR6HG4!``Yl6moZ5VQJP@INlBFcG}nlo82e3B^{UXz*|N3MRn-LVv1bXg{P"
    b"Kw^!#*qQ~&<su}5P@~7X1MV`JAH;=uN&zU>Za1Wj-dHS@3t2cUU>;A*k^A?T*!`nw;dzzd7DFW*%Rgm-TY7`+3FdZWz%4RR&0yRH"
    b"OYg;EE6Mkj0Jpz>j$Kql{$iNC58O_BUlETvQk^uZ!-yGJ?EtrAwrn4zz-?)3q&-!uC*al=DZ2p4gf1Dvd<oCkzA6K5$-UzE^9;G$"
    b"y(=y=h1)`HSzO$HOIGkg{>ut>g4@b8a^ut>ZcF6}SBCZjaNDWmGkQsb+tPPEC9+IzJ8)j#aDu{ZkrgV3AiHx(6Sd_mOuKMf8V@_8"
    b"qZZs&s&1acE4gi#{?c`N!EHqv{Xw{t4UZ>^JlqUjCbk-lS;^34`(>TE_fEqt-Iyqf^z;YYA}VEiqUkx?BqpA=R(Zt$*w+3zm4+@p"
    b"1>16-UEXdM*p~9bxn!PiS%FK)vRu;|G1uU>+_SVo)_9GCER#!76^zmX(&En|#<xU8qaZDfy|!M`|Fr|scCs;mFV!W-w!bGXlSXh9"
    b"b9etYxZQtb&b13>4`(6la_q-3mm}DG^}w`EMbiV1QMhIQ3)6NYbBPA<oMEDY*q1JaZ}h;lM7Io5i_dw^S70~SzpLkjY3(s4Nrn#u"
    b"g=s-W)XAJ5n3lY%BN6EcOpC^g7B3RX1JfR<{Lx|0ti6SZ6_lB=5DU{b{7eg4vl7!*QCsnllFru(n_{05)Rn;urKN;~IRt0mB7QYL"
    b"P|K{DZ}Q4pNbOdbm)n^EwSWEhi+n=`Si^H?#A%tb5mAyYx!NFs)L@(0rOQrm%6Q-kYB((nfc5Tpi3yzc$70r!)BgSQ#c7E@Wm>R&"
    b"Tq{m%n;I(dhO_+R+V{f)gptxoPD^ch(Y{QJp~`eCEPQ%IFtbZ6#2rFi(@SfME)W7G#Y{{~%A4{LUxKnND8w8hG?|HMc}*M_U7RdT"
    b"dvH}SY4QF~$F#ccOO^r&)6$cH*z3&1w169IA3l6>OiO+(%i;DHJ9IRXcj4<KnamD4JG$c|8ZfQG;;wq5TVh($4V4-i5=g){T2B2-"
    b"y<a-WMSiEp9^<&Bx0T^wss3joNMwJf+BP>Sqb;#N2Wjy8l6HP<kg<2S7U|2{KTf4^jVR{rYQsfa=M}ZMB2)&=!NmKQZbab0>lh&R"
    b"u+P%rKpFP+frwLC6wrrtxo1-@nniizdKTWo9PFFy?KvwFlR0WJ`yy8-+HJeCl9sYp(oxH6T`;(?&oaLz%^!=VRuegD+1}f3w)!CD"
    b"0`Exk>NPp19)7gD%j^52%oZghy^wxjl?nFOAFeiAl^n7@XSph)8Y=GiKlDs4=IO}%lA&%5%!YXQGH`F$r6O9nLXww`f&t1J{h?KH"
    b"rOzEHM>(vJjbQ}ovIDa}fi8m3xEH}6JR}%Iqi$7R*-6m~Yr;uhyA{#K7C-(i{#m=lIFR?`zvL=k=9G3jhO-S`%Yjf2<T2A`i|Y(s"
    b"M%K!xX%{a(pdfSxk)cfP6Y|RSe{fiaAuLjMP(BaDG6SUVrF*NggV>`&R(QnuKrES%Z2EdMkO5*D&~n_mFY>r5<5P`!5!31!%E+cU"
    b"RMyBMCe_S#KUnp8-yesi31Hon0Exr$HJp?qRR3^TH52pDoAYbSZQPArbrR*vP^MUow=~=ta9Bj|Dn%O!Y~Ri@vF_GlfkciI-gp?6"
    b"$`<mSiYozyVgKGuiNb;#ns)+x92UGSM^F@^a-#U>`!ul`TB1FPNF)}KDpeaZaDYfG;RN>Vu~YijvddPL^y(f`0!ZvX|G3Iv#vi03"
    b"=|^JuTZwfGKY*w!Iy2NWEASH3wR3(4eP)rXsB2LSVvFP}QCDJIFP7J6tyK#nC1HH|nQZMI!#j>6>^ze#Rw{7sh(zH5=z~sFIBuA1"
    b"m(n;X7wVDDP53gU;JhvOMDnohfj}5U%AWbWxOK45+vz02_acuOTNlwM_3PP1SB+aRTXkiMqcNccPLUgz&YweXz<EWxq+8fe<YD!S"
    b"b}??S2VVL4LSiL$$9o#~VQrRe<AwSwyLTxS=0U=wFkZ=(ikag-IaT8o=yvs@)3iI1x{?zxD2;Dle=gX_UhzzLhUS^jchG4BoHp#-"
    b"3{gnqC=bK_dcCcvZ;$CP%KL|Aah{<b883O6VnH(GIg^*qWh-HC!Hn=DjoF|2c^?SGGN#^mYsLeylh!XLH}wOt%*QZ%M|mnB)*h_5"
    b"dwM!58<eG!zlh`af!IZO!_6#L^>SUzl-PpeofC&$wrDhNl^?!a`$n*NRtoFN#@I~C{Y?;yTunja`-^Pm(8M3x$LGZ*IN09H6Y;c6"
    b"yx6!bh<h~qBHdIDo^7l1OE8&(UYNOKdG_2PO9y7;q^?v7z=-2zD8;!k-eO8RA9RK6ZD!H&wIzXLqq9NzL<wDa=BOIG-!Mw6oR?T9"
    b"#MGJXj3$=@H_Uk?b^Yf{>~1UF@b)JCDCaF*=>a#*&f7U8rpgjdRGD!R3UYmAP&n<@bgYuu6P%Qp+ydj$q<3CBF9C2{$!hUZ2xU=V"
    b"KONBJVb@+21~F$`nri1&&=+j;Yv=8<mm+nKD~y|y*cw6*0$`|}mnuwf`no5vE1948g-)2dnEh!mt)j{EgTyNSY{$g|iET31p-S4H"
    b"J$Iv5Q6NW>SbQHS&*D9H5X*-}jOJX=ovWD&W5NEpbFmi>1k;gl?D?M<;Liz#1t7K;DWO*^yAERM6EC>Wqt}-wilQA#mOzTla(rvD"
    b"R(xz0d)`*&{bRF4l$`aU*``#c9o@&ESrlL#n?o4}nzdVwQ{LU{3uCsoYm$*(eD498Jxnwy%xn+D5{9$1={yNyK|Hk31#QN5yHO?9"
    b"h@S?-q6H|b!S$~&nWD=D3)Tx>{(ElbVAejKQo<qR6}-e7iPyXiUhZPy8=v7rW|2oP$1{mxJ1wKkUgt_5ZbO!>aFIu5bu^S&WhR;Z"
    b"^)86aD!+u~uRJnaST2#(jwG|#Pqzw4)+4i0Zui$e;$)UbuA=4kBeSG4@fz<VvwD)qQlGiYxVZ2ihs9oG)*gk8!|eE+xAewcN%zuu"
    b"yEqowCMjezlOs~)c3Zhr!EXsUpyn-;n3tSApfgV>b9}257rV~aOJXKcQOjr=b_sW3#~*GNIdSoC@#Jm~-h#>OB<^M-!P|pCc+~sB"
    b"+x7iV*l@Wim<>qG9v)t@T*=%fkf1%D3od5faUaiBBnumqpFCI15XpHWubFQ`d2<rpR$&)q3$>)Tzpmcpb|sXf+jBPEip!4z%$N1>"
    b"EqgF-pvZ#;-?H@K1^9t)Nt8J~>vf9~2M+UrupjdjVg^N!-c6p%W0eq>kkK)x99{>KdpB?{8(%^X;?XUf+puP;IQez;da3IM<0Rpo"
    b"Yy>%h$G?Q|Y8zB{7^OjF1J`Ez8P{xkpvxcFUS2aYrj17;!mT-jY<wk|+7{)!@IVeU&%>)gjhmtPBD~TxXx5s97vsErf=*ooZ|xaZ"
    b"@ot1UlY6eIt!f3-7QD4Li_>bv)d=1;bOMsqCcORm$qU~0n(ka;D6fnSE?wtpVo1d>LZ1@<9LE!9GUr+JcWxQBTiE6JTtNdHv2sK)"
    b"Q#^!pHU>j#ilPOO3AHwAT#>e+q_mX5`tp!vG8!;co#pEY*Ad5i(gM3%fn_p5;C(chn}K{$(PHdz>)X<i7)2oY<=R1zN2S#9E;G1K"
    b"EB_$PBxYoti1s5dd1%VeJTDwHEMcPECwqs7muDnVUTE<=l8hhT2oD``NM(zF*ke;3=;r|?eK03HHP2UkteDL0qO2`S3y7z$_@!|1"
    b"rZtzGh{Z1mfdnbby{n~-nE!C=w&FUf6Mp^+f8r!a+l`xW?Xh{}fGjSy<EU{K^#QrHYyx0g()bkxuT8D=Jhm_kgawyga>}ZhdpG}K"
    b"!*3o&+`B~Etx9RwX0*7bH1x(WhV8}!wncEM;9?YE`}L9pm#rgqk>c05c9m0Es4Q}NFv4qjz7uz#o<G4^s3Ds<4)88X*4}VH1=K{o"
    b"vr(5l8Uy4WIg@Pp2!*Aqz@GqwHrpH4+1{KRy}OsUwzzG{ai(goZ6iYmTXjn~Tct`H3mMQZ>CsL}y{&UZLaFkZrJ`V1ra=m1myLaA"
    b"1aBK~jmx@h2E=CK=8p7b^{Z1WkLP<PwME0vG1=d8I(DhXY;&p=QeP6UDim=JcWA?CN#fJ&t$RLR=TGk_F%V~tq_!%FVT<TN#6`8X"
    b"sts|NEQ2m{xI^x|D`kczuH-P$g;u-MUFFbBiW~8bWg{=k3sdXj=VmH-8RTu$QQ61~NrB(^QwVH3IDue$_HpZw-{{hoLDSq0PcDc4"
    b"Nf3SsYAeH|LX|x?el-R25iMCGH5mn=Z7h-I=(85JRk8qM=Jo8hzrTcjl&+s14bGyre4I=+%B#j@sJ&G-71UOd0YohH=eO1L2KAHX"
    b">cX~v{~)k!A8L8}{I*hw)$pW%Z4aRaq(PPBv`lI=wn>BSWvM35&yg{=++jd{JY_%zTM~j#je=c0e5>{|XJ&G;ed<@~i7h}a;XNv-"
    b"?b(*=A*!*6%U{dspv0vIr&ZvJh6BNA`4<{6JWk8Djk(K7PRk>i=XaLn;+(ZLCyIRCU%Pd4te*bb3O6J2bELs`s5rHIUXqfM3E-he"
    b"Vkf7y9}da#EeM>JIT`z0Ph{rG(#N$T_gP+MG=a@wk~l3h_`N)MRGe1+8N3k5X(?@ytR*?^U>;K<G1xh+MnG)gkN1l@r){caq3b&R"
    b"wWJG?zSI0(X8U8mO|{b3b7d8TtV~W?i+u_NyOqp@nM|~U!EP1FD(AlY0O7PK5WNz;>8)d1#4LGvPU`(%=$60*JIoTGaWdzakUAAN"
    b"52sT?w}d$@jtIqJ=zpPG9V4+o&y!8H^r*3UwCCswbh}Ws4$?<vI&7(#q3I)TCD3i>e&Fou`ZPzk%<egZc)5e4TXcU@DFlITmH&?{"
    b"$yfV5{na*Pm(|;4oZZf=s)*(B+^|~`Y4PvuGWTP*glY^1#^+VlHgxfbCp@q~9$R)~sHPItPBI_K*se)pUGK)HT{G9X2r~DG5CG27"
    b"XrXMf{=r$SswyUo^kb|vlj03~26`{iR>vHY17c81_S^ngvJ%ez`uT#hy3`0d+AZNMO}t!cQI{k*YpZsfLO4zli`;sYwJx@KJ>cv?"
    b"{nA|)D>#de1vPw>YXE2M2V;*V05RY!Z!&wnXuSu{QliHbZn+T+I7^^XCnM1JWrDL9n~`<$EC@KOBh`R;yWS8sOQ9XbvAezCV@l+@"
    b"oD`phmfb3?Bax3REP+FpaZG>pw%yBYub*qgW(N`lRq%~uvrHoG*xY>MBsR<6%#O-+g0j#up#zJK3`3Td6`6$3@q}g>G*C0<`E&=z"
    b"f?d8mvb%GdtITR1_jokj{;3<EK`H#xlOpXu{E^~tzrH6TjJv1^V9?PfQB?&k8TPh}HEv+d&2BbaudbU~tQQe7Owuv&X-Ke28Ig2s"
    b"XJy_|D%@sxV_^pTuX5GX9E;-_qU7(Fh%P%#^@Vu2vONb#%ULQocdP19JTd7~M7wxyGV2HCTMS3;kb&}Yeq|(m9Hff!5|u>AaL{Lk"
    b"B=4qFLO1F}BC>m+hMp{P%-X$B1xOs3dL%N#LM~aKM+gV^rs$*SQ*reB>oZaQ@s(+vyEmFuQKJ9*jqu=wF<_k-%YuGo!PV~xc|D-F"
    b"BL>1ocOx2C0x2^1?Vb+oNl8oTywV;6J272yEfhZ!Y!wJg45D;0Q4u?jAKp+BMG7Zg*iIxr<BO;vgUh0FA=_tXneTu5V~K+&x;tI3"
    b"T>+!~k<b4qEQ>pnfYq_%CHkg_0V(au`-?TcKz%fc`NB!PW+u!lU-2T5I;f-+A$I#bvxSrsTk<o@Q>>OQgMpwea+1YrWf2G6yj<gk"
    b"!iS;Y3Ixksi*68hHqqYWtQOG)O`w4{V6~Sa`^2_i9;%(HLtg}hk4I(|Z^K)&=6Ph611a0tS%1{sk^`#Z2!9`BkVP1UjkLU|V~R=S"
    b"wTi$oIb?r-+mKkCBIsTtgSbf7h*u7g)O_j3u<E^2>KEz9RClAHb?J<~N2G>MiF=dY2+U5_U2cguzq4s6;LpN%J$|CVEJ-UgxyNlL"
    b"J1iOA^pHlGrjm}Q8Y9Tp{*sRE%DyZMVE`7Yy4p9+h@_VDwUDR0*>9W&VF#ksgC6UA5SAe#<Sz)bRvvpq9+;j_#(=Og@PfSd4>v5M"
    b"OH_~{;c&Xj;g}BR$fI7WGy+1rNKePBO|9<mpU>#Zo}pq_n-8z@sAe`j<5N=X*n~=;-?<-OWutmE{(gLw6B0wP2<a1F#SO$Nn|}uv"
    b";83HMTv`vXQk&SkFfsuv;a)6eJri|{QYV?mC}aE~)?cr=iMmkAEvICC?pJl2o|-v{AXdaVYDaHjm8_ola~UD7@p)Y(+@%Gie}%W$"
    b"F)7{H;ge-q#o5|auKf_}Aa`lr9*hmddK9M$11b-(vP6?#KI8k8EujiJc;pvk%(;j?*=hAFytPv!Dg7m&on57u8;NIMPo9d>N#(ZX"
    b"8C%KEr`$Hq*3MI@Vqni5_qZGcn^3S(W55qj#d*<5@{JE-c=hs8X>r(OQ4{dk;<k;?6?%$BnAXO<f6!BQ(zc^pNj4=rJe-=wNbV?l"
    b"I@N!r!nBueyipIqDC19K<_HoYm?J79A*zjXsG0#7BC7v<Nr;_QnR4`=M3p%AiYXwvjnPY!Eq7^V>Cdyu$847c>&1ho-0G8ORJ>8A"
    b"AkdPt@I)y(@D%<>yi+~rgQr;fRPQw&JS75QE1dKzx5X4(75E(24tL(g_dw28LQz7&?8@`IZ#~Z{LOCE`IFIF<K%d9#CU~N<jW2Ug"
    b"(n4OgF|t7#+t&|xiV!cVn-iYm&xNJ+S-xoF-#?9IVG}Zo?DKQ6a_`f*7`F4SO)Dk>_MWlkdA6~RwRc5trSNH^s9~#cbR|Ar(lc{>"
    b"dHA$xOTW?lwuetAwnbtG_rs@P@D+>$emYcni8QJ`eoCY|T($MbPbpL-^VqKv@zY*#MepY{)gso($_$y1e5}kX=-CLzC^b`9=}|NJ"
    b"V;_9F6#g3iZCYwMrK+kpQj6(p)X9Zp*=KAeK(kQyJQJTHZLtGstZ(4c%U#B(;Onj3a<LF1vmZW1?MWSQd-znKPeb66__XTz%LKV4"
    b"KIL4%*dQ_sgipQWeuaGyd`h4XJJFB;fKPvaiAfaFaU_JLJbcPUQkL%RhfjxOt|U9uhfh&sQ?(PGRaI#IoaOOw5x1e>yO#O*DN?1T"
    b"eD}vs?NT5*CoF_h3P^-A9H&b9U)4Z}Lb*INiY6X?{mOt*`z!s?St5m*UIU_J$yD+$*tN_7U`np`vW+JPU4ocyGS;Thd}W&@QI-Bw"
    b"`G8-NF-sZmeKexD*Hu+T)b4yq#++-3N7((bQGSpHvMoU<Y5`2K3GJAb%bHkbqCGZ4Os(-FhbLcX^smXP&}btwmTtrVlc3R~0OZ{>"
    b"%a~{7B1$`yd%#lrU<xOaXe1Ua?aPmg_pwoi%Yg9EQ7(C7243Ft&?w<O2%AE%BQ&~bqi41Hfkp}1BSWt}G^+W4vUA%*qiB^b8g_pT"
    b"9N^i0FqZZ&P=T}}_$TS<5?>+@?A71WTQI)29rZPhlvSDRU;i!5VWr1=r;~>g^P|RA&~?cgQvy)SeBb2VJAsFzRUI4pN(##l;RD|1"
    b"QCR&W4l(<gYX4p%g<O$@Q4LgXBG)5#e6E_9YSn{he_vu*%6?Iu+-Uv)!je#``uFn~EMp=*;qe$OK`!Kv#6ETZ8s58sc0pi0j}Ei_"
    b"h`vZ2JUC%$HxP}je`LN_+1m`0Ei4V^%5Y!KP_PDTOdEcLWPG8)u4<0mV~ag}%Zuwb$t)_G#pc=~*_EqWN1TN-^O<ZnnGUo*bhjxn"
    b"qvKX$*w7-B@(-r_K|<zNh)Y-=*Lrd2za@ZUb4DvhoSrLjbr)>C!!wIPOIkAQu`MjK7%yoBb^2)U8zBf6MOblOsPhWDS7l*DWAgsP"
    b")iF@rxz!iHEZSsD{gKRM+m9f5k*HfVn&BbuS##`_NqRY54K%uBAfo7uSns`Xhut#(gar)=Yw}Qu;M8ZHIFukOTa%)Ph!$E<E~#%b"
    b"IO?Rx6LzxY%U2{Z8GcJ%j@!e|O0BD^-U;j4!9uB~AT+-8z@EGYMwgxcC+Z0^*vgf>k<88BPrGdz9jXuAys(1YsUja&Nsp_&37fK~"
    b">T{)zJqr;X0aCsgY9mF<39UXQP$>0)Q|+YQYr{r}830Y#)n_jFUU3}lrTBU|PWw^tzyHeX(rNH0=L4v$j9nt3_9+zttB5YxufG<G"
    b"MvkKw`q>Ys2AE_OPNDjxJo@aO=JABHCxEF!@0t>ggjIR29eqO!HcBHa^c^vbzg9YK=^%xYyJ@PcGZY&gS>o=YJro(DvWD%<V5(^N"
    b"CeB;uE6PA-kt7H&jj$?{o`|S!7Tl5(!|7poz%f$~5*^{4?#W`OM_7wJ@me&z+VaPVMjJgh*;Zu^t8mb}iNL9wskuFs){QU8g@?#S"
    b"@xl5Mo(aUa%4^rMQ!#$hCVjl(#BM(1&7>@CHw3_CcT)uXcHuv9%C?>{yz9;LcC{OXLfLL=2DwEyR)Da*e^eHtwq4*ODof5HEaFDu"
    b"aryU4^N$Nru&2+YviKxuad0nc9h_3+z+U0El}WpM4t9BFS|v_r1i7f}-#-W{%T83qFG*z;o{m)KB$d7L6K#h9Q+otGFiw3`7ONF+"
    b"lD`}#mYajRe-eVSQ_BCo`-8F#A+#-aEubu@YDAY4O!k7I_=G)e`D&Vd6%mn4mReSNhMsqprv<Z<)1P<N_7>dfH<&CzR(#-^QLtTO"
    b"S2;<e+`(k=1)!AlEvhqFj5tiL+GDaEu~Ys33OmyzM|K<uU#Na?U+#ag;pYxgnW|SkZ9Qf^VM>)0VvqoQTcMRj?I+@qX;Q*u2bAb+"
    b"z(M65V%p*n>lM!eWZ?36(`p%sDo`yy4EF4mf;XO47Aj`5H#8V5wz}(D#el(X-mfF&eHbi@ms1)+a9ANrWQ3WL+^1$>u+XPSwP{AE"
    b"R1N8@hfW+$%o^U~PX!&%g`7ZG=N3Y>Hbjnx18xJbtCH;{09*%jLo#HSJ(&NExYA$HZB1u>O$TUo`E=vbc@bA474T@So@D<UafOP_"
    b"SlwGB@amRTGy46yF1(7Y9UR3{aKWo0olQX2cHvby-BE{Iq-s?N`!pk(a4QDA0FMLH4^Lx>LS$<VC{rH1dTu;HoYhuAf>&uPm7Nj-"
    b"S54TdUny$abui}tXXt;`|C2@tGk>b{3$H589%|CO`0Bt+ktlh`&VjG8;XpfI*18E_P2$a6LaOoA1hNJ9VPAZeZ;dnTw9lb}V=;%r"
    b"6~Ky8;j5p`r(JyY_xlT9<yb*X*p1OIr2^iKtnCZA5@f1jnz2m=CI~kur_LIw7jiAM!kEMQ5ESG}FIMb6x@0K79XwqlG#1jC4E1a1"
    b"o&~vr@G+FNOi#AO7+qtG;nqcvD;O81k2XOBa)l^~-_yA(IvK5pt!T@LXf<?N6&aE^F2>E8#YcpJhg&M4t5fj-w2gD#SXrtwCccKk"
    b"Kvzk#1_93=GJ~$>Eld>A$G+$)1Ufb&BkWSX=1ot1ZAJyJo+=YIWivkjc-5(KDPT4!TC>t9PVHoQEZGp}7)o@JRytyKOx;Nz(>;~N"
    b"*;ww7)WxYk-D{GaB?)UeWUt?^%9^(BrEpA-7C~yKQe`3WIFVM9>mep)B*Zd8MzwjCTe7$pZ7lO+(rg`yi9K;4ewQ=h{vD*R?HpAL"
    b"20&m35|gv(b=xR`z!tpzs)x6ssfDq><u_vWDR3(zl!<+w^S!s4bNsdG4vejKlCCrAteV}|Y(2*aq*Dm!jkaRyfDxsURkg3@m&o>d"
    b"*jH7nzyuj_hug2FiJ%r@hCaM>Vfb7%?H^Y^yEIQGxolhw>;}FB9txX9!KIwcMPXdmvzWQrL<UG%euHHTbFZz4%6<i}Lf|UGgKJQX"
    b"l@AziluuX3s%S@unC<!w<NhMbQFspFJ4})xRP7Y0jsHvA3TVR!qCb;iI0ouq&kx=nh)PxjmeG6l4~V*Cm2!@Y9ry6`IOMraA<-Ac"
    b"#t8)3=%Q;2HSl61I-4euIsJmDfLa4frQWV9Grf<XL+1XiUc5A8FAss?zTeJj&Y7C-h$RzVS`iK7?j1;%wXHCzGmd!iTLGA6)CZ?M"
    b"ju2A-Q<f-MCXHy@2bgXJKWWnU0Za#M3q1Ei!w7X34<X1iA1NzA9jBriH#iEw^skrU{zyuu{(<rU(^LIS>2bm&Hfd-uc<g6{C>t>4"
    b"4t8ZX?+2K6I!@H$@$mpm2UCkiR7HA9RurKVW22sa0H#8lafS^^DS&CGa^pBo&p&uek1*vv^Z?U|lLv<3PqhkO)JaFFky|R&YG<qm"
    b"v3@_ml&unP+Hgb^U<#RB*0TXG6C;i-C_8r`SprOPtRGt=<p-EH>0OBzOCM)o@=}$-`J91)bE~WoKX@q<70QGAQNT;tow8Ke>Efl|"
    b"f4U?y6DS?_JcdiFB2nNYKe!a)G;D_6uS6A|)46S<KQ~^%rDVV&Bh7&`nc&M9=VR`R${EzIWKC}_H2U@NKtW-Q6Lb(h6h=Xr>n+qr"
    b"7a8TB-H3INskILZnib}VOzne$CUBe6{?8ZZ3gK#jCR|miJn@n4mmTr51w3*>OU`xtKtX|A2F6_>KCMzIZd`g+P*nm2g@^|noE{2F"
    b"p94uKye2_GKi{l9S!u_}gzo)Cyuz^obbytYFAmB>hTTr6FNA{<#8gmFx2G#DFkXRE0zl*lv<1d#_5zM&@_{Mulzq#^K}jCN0lT&E"
    b"%jFELO2@joa>JmicF^O-eUd>8TO>%(3V2T;uZ%I!UR=DiBQ+!%^sK&mQBYO}#N&EjHUGY}zAGr9pim~zM)iQBK|!0`CwjP>IlPr$"
    b"a8|05rx!gR8a^z%xc;(R8&<Oj&iaEq$vz^-X~fb2@+7FCv3W&`uJX)?je~Zd0^p_wBSK(ElUbi$l!@TL4(&pt?D83*9q!c+@&xD`"
    b"h@R7rI9GB2AXBdPAWux@3V9y&L7p&MG#w2%l8I^O$H$^-ejv~9cO!WO8X}m^HS?u{$I|2M%d_MMd1Ah?@B<l<(h6i#rNG3`^JCpB"
    b"z!J*%4jCyi798T3>4)nt4L%malfKG3qaaVjBp^qj#T4XuYH|MM2YE94BmZa23wd@@yQRu`kmn?RoX2{6+<Xh_Gn}z}a0%dK+Ky4;"
    b"eBdQ0v2uh%>4|8Sv%EZjbAL^Fj9n7UFoMh{?2=jl5I={Db(3@a6wfR4K5Z!>Cd)b?NO=scYRArzTsMDG+J8k1BZTyuv95^89!guU"
    b"Pa~?Fd*r(Lf}9Lf2g!0b<aGijogEWuOL`zD5y7zH_6uwMz9hOmiZD`x=Lh60jDMjPw-3nK;Syo~yFMT%-sg&*zKT$kxE!iigjxwa"
    b"nndol>yuj*gvnv`Ku+jS(542B)I&m(36^1KE+iB+Ah{LuDM=U47_fyAGbu?s&m~6B0ecciToJwG@F+lBT9q=3a@jWw1Fo$}Xxtmx"
    b"33)(Ae7LYtz=0+W^fLyou(Wy*1-pVYwrs*mf3dG@AO&erfTftC;W!1>?JG21NRnpzfu1suKsOubw#BBM5rJTshn^C+%~qS9vXuEH"
    b"_N<X20(v?*!I-WEj7Ot|*pVYPKtm)Ccu9#j^<06!9u2_LtibRc)`bC{!sx^Ss9f+=qit+&)&)-?jh=>VgnhWcQ+P*N9%@%<iegY;"
    b"M*5NZTKGj<Sr<;FaO@I}J*jE3jYHToSZXRW-Wg0l@KmG+z|mpQB0Lq{S0WE9faNK}dN!ZgZi4KVi9_X9Mt&@}L0&mGlK1?qi+W<N"
    b"OBw@EMW(ApFFin&vjhHRd;}(jlr@MQ+67eMRbd`>uWU@Ok)2%(oBi)pV)R<^v<W}0aN+s9>6sEYY)B))&iE<kC3s&X%F5T9>0ilF"
    b"n=?)<aIxri`@>HOrYa@U&V`?zFWq1n?2DfgWr;QO#aLN*C@8LvwGh>!>Z^HbZAA6^((l2$5!ES6V)5_EfJIhpbmtFsIv+9FHJGv="
    b"<9`OJISh%V2*b*3*fd4#0T2p6apM^9PB_qLnu=2(DV_*v-_SgDZ^R0~8|IvT!$Ac@_!|Wr>SyQZ$&p8{b*l!XD&Hi$ae!qs0xb$q"
    b"sS2E4Av|5`5Rk-}-wwT#qr1yaEx=RiAY=;T5;+kMvk@*d8tE!e6Mu#_C+Z_~pJx>T4c&BKmAE=FafBHmGbN`0rG(#p0a+8UE0-AI"
    b"i}<W!fW%Zza?A`13JBD07A~>bbKw>_k&IfGON<4pVX?Er5)MqP#*9!Y+<)06x)?8BM@0!r*oRjJqH1@FP;2@>dh4m5OF6G{UYXqq"
    b"p#oJA?GCzDwWxRmH>D1M;@i9!O5F~fN4EHN$|<e@<U*gjKr3;?U27;jg0pkW&JH4lX@IZtHaq)07S*~WP!&FIUH085>el3zimtAQ"
    b"E)^3DQSFn%I;jr_`NN3LJtL#=!?OiT-t8^;bUhe$5bH6w`zYdIm)y=I9M}QS!fs$<y1jJ4Ug2eO)<DLnGq6{9{AYz>?4!F@alpig"
    b"iU^QlyjQXm3^%bvPAh=ciX=M$V*2SM>B_<DL=*|z#bcj9DjpFZ7+|kFPeaB#29Kv!t7=NDz9U;U%SfrLY9mrXtuQpso;xgGm0RiA"
    b"bSBgeeX5P*(QYYb+W^OQln(=~z6LM~pk=G#=7i`KdLDMaglMdgy$X)NZj9E;K&BD^DLM9qcN#T!mNrj^#7(BfT&yrlvaqM|)J*2&"
    b"0|9joSQb18p#h;60m~{ofi1}HD1fk7#4#XSR?>sQ5~5s4GVrDc=310HO19<-%vGk9NEY*jSb^6z<{>Y6_S7zTG!LU+f>^&V;a5oG"
    b"4b`k%h?Uco34bpaVuh(7mF0R6E2Hq!b<XEkOb>^>jU6!svHpIeN?k8Z%$-yhn#?%^>N)~q1qhvF3Rx{HUT-7n<T)WLCw65i|LV9h"
    b"R%LFNbrDm>kNCBbJ0JKb6q{2tL>8+eULkJbU=wgB{819XtG%0rciQo<I3pA=bIDI=4ed+<Gg%OnTjn-jxhTVLC%BTv3auMzcDYbx"
    b"Aqi^wFc_lJGmc7QI|fu(B_uK~ZM+^nSf!Sk5Y-V_<<@!qjuP8tzz&ykqx2^jou~YfDX~Si+ZuOi7s*pu0ao%%HIS{4l2LDf3{n#j"
    b"l=Z*mp&HUK9!NSx6i`1Q1&L}BQqUxIIx4!>%#!~nSlPG>n1@>bE_vvbbs-L2Gw@5u+7^F1zqF~F$IKL6k>#OKGbiK49HC3XFA*j*"
    b"kmmB7eJlKzO+@IrX{*dXiNYgYF+H#nCr2l`qzhISK5ypjo)(lL1*ccdAsMAaIA>wiu+BlKAd$qasO?PUB9Q=n%tmZq4H8KcPcG^H"
    b"*zh810}nBkLqOz`RSpIKvtHEk^E~!I9lzeo(WqcVMG-YEP{+@+{XrcOw$>q{;d9|#a^L_EYcDMojy8WE*d6v7fZhv^d`}N$!~^7P"
    b"w5H^PG6Lq4MjRZmC4*N+O08Jj56FnAoS3$C+-y|r*hxno(TzygS@8twQc+%ACuhRImhE}zVu!)Jz!MxHiej*1BCGith~kz>p2D$i"
    b"<S8C`lRP$qOdyIRhH@nI6~?(jzv%JqTM-k-%$O;kRq=}i=FMNCi<#Fpci|jcQ3cqLSng-g>jw#f{br>yIXE>E$9Q0cf@olwTIjy1"
    b"E_i~Wj@x@*@F5lG7AGvg!>shmN`u~Bx+#bOux!g0D?G<Ie3aFr=%oZ<O2qiwnlcG7Cq>Y?4Hoflqpj4E>r(vpkQEZtlvBw&DpmIj"
    b"dI#icy@>B9ZujE5uPcAdRqoS?wC)GpZ8o}!?{fH+g4|&iL+PGFRY&|Bc~j}Eeb2V-UYj&zPve8!;VKM<xP!cnrEP=1cFv`1ewGw>"
    b"f&a-lmC|)y<=almJEG*4yRxJW0Sz|NpTGj~#;L-R8u`t>CZvt+z6bCfL83ectzQ`GpLpJRdZZj5<!K@dwi6`Ip2fW`oHvPafIJX%"
    b"d!c!VKS|3ur|x)Y9_`&(1kn5DlSI<(cayZ%h4X-rsjw->ADo9aBOwHee+D>@fo7*136iN3qse2!Or|_IufqqS=!o!Cnfu^3r3rg^"
    b"@<&EliG-R^j|jQLTZ~x_T&|1UiQme<-D6^H<PM$*9dkI6CIv%uHkeFk<OSsbcnaPIp{SIV?4ol*BOEB0q#J|dt;i(mf^FxiJl}oZ"
    b"@w8oIi|qXfbRIvjHl^7T<2f#_hH)jkTkZ1+5i#u%(l_fhh-KK0U@=r=g4MV;lr!P|CRh!tX25EvLr{a@t%-boMw+UTHu;&2a8^P;"
    b"^@nW{P^~=dO^Iyhl`VuKS)nlea(dV=^acbDuOjF+is{5dwea@=7LN8^sv3F|)KhS$Ne_BcummV~I0Dnleg7@_o6@qebB3L(qP`gF"
    b"XlT(N_9kMHjF9%j-o)mlRK2fTPUSlfKpSCcN#{YCr-V>nX;Kv=ER|cR{(#vi)KI(z&M26TY0iX46<8548y!+t-qE-)o2oKGpzps*"
    b"9fkb8D6~3#%v%e@r;FMPQ)3?<vj1)`Mf3aP6*(~j3Y^2eU6^eZ;a0Q#kQ#n{w%Y#VnmledTh$B`7r|$X2*KvW%?qC~Q)9qZ!+ud<"
    b"8QnLZWydwZ+^!I#8k0uAGUOQR{Ooa-3oQG7nG87yc88sCqZ+BgDy1K0gz4%7QQ<6RLKOMWg>{3kZ!L@mgZ)1Cjd@``l;I9U+^U!n"
    b"JIf`p-h4^8m@uMo<_H+9t7F0bre1L+)*tLWi@G^}9}4!f|Mp!BxLtfptq<kK3Na-(1az#)e*-WR@o3>WtNGspv%daeh84IOru5V>"
    b"0<->l+4zrZ>-*Nrf$QrMode0IB(q>2^1-dTtHs#1gj;2qd}+A0FK%T=ayn<vuB*L)lER65ikX=55g_NpFj+7aZ9iF#9*qm8qLFQK"
    b"Z@4fONdkBkg(bUSDy#tDg0A(Hc}0mtHS!Ug0wx%^oc+CAC~GJ*87|wnFxBr)8G;wwR(`t@Dox>3Fn>T@0)l9eWG9wogzXuC0^Uef"
    b"4s@wMDIQ`R!q4{A-BHvpAY4$ze$gxhzEpqLs#V!z>|iAV6wakeg^ez*S?~<LwLmM;`t_&IV}_zcb#LhaSIl)GV%iQ!z}5GqELmKZ"
    b"Dd27wxS}S5UJ!Pd#;vBJQu>9FvJ_(HR7S8hZ^mTZ+Nh_k*$idDb0IQgjSEr@GI!|g_7&nSC}Nn7Uj<*2n<g0!HS}|6@lk#we=YUG"
    b"PhUSIa=k)>$>%8jiu33ivy7ud{vxUxwgcn-i$lV195%+qspxhFGU^ZvP6cfyIHF-FBTx#7c7sFfH`3vU3snhJ2T+P$ghOM6O)4eP"
    b"klrzzTR93j%a#(ubcu~-!7FIn<a-*qKiDr}rX6|g2DpCD8Lm7KW3*GR-ONlWio|6!RbBuWCi~PH7ujJ@0Iz~1`EX8^B{&#qx_k~`"
    b"uupv%FJrwa+%bg=d(gD}{&@yCW`RdHdMxmvY}fH*06EC%yJ7q1L4x43@3#UzW66-(5+b{<kN`&I=~}QBL*SruafLu`u!<ZQ>FD2M"
    b"GUI7y$AT6aQ3{TZ>T1bM!?jWCui2EaGPYIpgDWKPfMp%jNPY+N<G~8q7-Mh)gcG~TP9e2+`$!EjpFnF<E>;FXj1o7@V%b<=YGdtF"
    b"FM76RWi;=$1$rh^V2aG~LC+c@`LZuE2DMLCHmg55qWCYsis_<fgN48tvcBBUqDYw@+uuMMF%+{s0yYIb`!(qkdIrZCkCC|Ppl3`f"
    b"8fW8G4fd~}Z|3#A5a!q5)5fjS#;r}5HIVAr&TNn<IETW5@U#&8O?B7j<T$5|1uMv0Fhxab<A$JXQ0GV%kX8Gz>aZia*~tiJm2?;<"
    b"1ccev%(g^><-E3SLz&w1u8>-iGqtBUcfi}JTSPgLZOMxSx<(|1Ks-RV2>e_gIz<U7IcgM#U0Kpui3t0`RouZw_pqN#ka2?O^KM$I"
    b"ggj)XtQIlS3UDF8qeiQH9#$49MrGT=v8<a1Ls_s&SZgD;AcdE_pn&g(Qb)wSO(6l5`LTjdIFS5rE`=(S3pgTx0bl}yY`CCaDk6Co"
    b"iPK99WuiQ&&ey|jLCVC2mbIyBNjYSQaAC0BcYPumB9>}}nX^TQr(jm{Gssyoxn9&Vr1zlwTT^lpIgwkeBwyeg$O$wG0l2L^Z~i83"
    b"=I~&9@SYscUi3KR5w@(|26?nN7IxaHbu)3t?8A<(@`E7snErEH-r7XALjY0AL$Hc0Iw`iTqQlglZ5axo7fH3bTc$d@6Q8PNCS^Qj"
    b"CzA-&5?)pb>v0f6g;PTRB_3QIfoU}bYXZSqV%X&cfq)gCFyT-T7m7-A#+Lf9+Ep=*>sWo%5};O=E6dEGv95A5NR-zb(St6X&2h<H"
    b"FKiYoQ<#m0K;#l3SnQxU87E|ges{`z%*;-$)b1tvAv)@ScY(PY0SGWqyo=Xu>dusnn~^r4FKK8=`FshSG!&IXx?kZTV~-@iEemo5"
    b"eHA>jY4EmjD4?%~WiBv+(>0YHKea`l2QL0}D;khdWHE$u*1sZoFltLH1@grikG0V@p4%+Ag;xuTK5i~2c2B!07b3tgbViBDWDhq0"
    b"!?K7%E#OwbFidm0Oo$)!MamMJ!g!vqZ1r&d4BQI(`o08nhH{5p?|Hs*FrMw%gHJ(Ua*2ibag#c;!r?GYx8|=XCRuq@ZYl(Q{eB~$"
    b"FP=n(S>-}s44dScexo|GVmXP}u{2PQk+^Y7TslHdh*#a1*T7X%$HqKpgvl#dJbfLiw+n`4Wi>$&x?osFEr?zC&COJ1R3LoD!jPRL"
    b"StedA?6jX4Q<_I@=u3%RC?sy8rQFe&(afjPGeG`~QSlGP9KYCtQb^a5B!IBx=~w_GT^+x~^Y*D-XH+nO^D(h_%@68=%qQ8RYfGRm"
    b"bhJo!t9!p;jr2ghfs<6a-l(`UDm8_G4u@EB>;t%AFJ1z{`WMtC)knid)xvpIu!PP~t}e^Mh}`L%MS|XT`8U)BDg+scF^%P8RUr=i"
    b"#K65b*YZ>?%&$h|-U4-Hh>!}pvu8TF0sN$xeLBAYsB0-#M9DKxsYlL7mk)&lD@Bf{5oO%f0{lAr47@t5NuLiYx!s9iuWN7$ET_$<"
    b"M=<gAL2dG4^SKW8CB^LIlr2w%M>bF*jLX)WU|&dz7^N5Ign@lw0HeIX9d(M*N-N{)VrAqOd04Eq5}^7NBcmY_XC!9qE6IwnD*-x<"
    b"fWyAtUT~OZt8A(cX%!syp7(U&u=C+*#I+Fy9EOr{k#tP3--W~Q_=gTWo$o9-Y{*p!d4uC6F$G0ZK5%o|0f%9Y#uu2g^$Uj;f)r{*"
    b"-T{Z<$AUs5q$jJ&B)BPL$vBN=c&p$^MHY7sgp7G~sbZ%&sd6hb4zI7?YS^5@XFAKeIc*!zj77(;R)#a~WpbKCYC@TCO-{26YtF-;"
    b"?L-blwq)l6e5xK`fdWx6;VNKU-xwJvKjS&y*R^#n0mqojk5F#PqX##1=Qk47fO7eKh+y1;be(ghVgu3ggSwDJ(%{NX{iBpCiqo}f"
    b"VHe2<2469SP_F!Sg%W{oc9Fr<uB9o2U*f`o$BchzQ(n+y?6E^Uw~{i^=~^yorik8*M${RSz<?bryEySmFdEDa+yO>-oJ#C<iUvqI"
    b"`p!xZJ{{>Pwc2VSi7SZJPr0(<jsmQ06ayHC1idgR$d^8k2*ZB;N5Af=tVaL7hVq;i0DA~yXhjBvO=Q1d!h@?p1wZ8%g6?(&ag7Pl"
    b"q%E7*XA~U>7_T+G0klzxnTpUK(6;3ZtnPO`ply-5RO`6bss`F<b=juY1KO07bt>@`X@=wPukml7jWdvaDgqqIgv7U$o#l!e0NTi~"
    b"(%{xS1_5nFGif=?go13^9z`7a5wu$aZTAq5gg<~bsM?SbOQg>LwEd_(o^I~kzrGdoevM0+OhP5jE5;SV*%G>ot$+W6vniJ(0iWiJ"
    b"v*9hq?-xG*Qq94Im{LKF5B7#D8gj8z>Ql|pLxRwemHbq5a6#yUZq89)Z@BVf4YSJ=#C1VFX@_1ajlVDPID%Cx$Z<bkP!KlSt*|^2"
    b"@<vLzVyI(0mxZWoxrVJUP!bw9<$wzU5LgziZYDPjI5m7NtG->A(R)Y~!PL&~stjA)XdkH7l-gbAy564U&jzGndJ`~^AT-h-&@hLM"
    b"XCIm}GyBc~d8zRy!GxweF0uCM=Qy_ldz9H{;-)ipn-@Xjpp+^l)FML55*|XND#r(wb@6GXDhbUWv`hiYRCwVML@PXjTPLP&UTZ?j"
    b"@O7lYsG(j`3eWF<Lx!DSpILa>d7iN+44!UaW9L`f?Sr*Zcy%G;Il|3_jggPq6z<la-c0l#fWP{nF?6&{yJPqzXbe-6E+d?Ba}6_X"
    b"2ki9t2OMJf`-9YQKd4HND<2??8X4YY>kkNnGzver#86N9goH$9j@hs$1@x-qiIGw|9_ZC8C2n8!Vq^QSmkms!vJ`A3MR=kxuT8ck"
    b"O5OH+GB--SO|H*+kQbH}lj;9_kk{`bM35H~T%vzQ`XF8@;XlkAFm!o3$$u?c!CPmc6V2RiETE>&=!{xkVU;9!3&MONO>+mtr|o7d"
    b"rTZ%B&TjMdd;@O5ojbSn{Np#WPpk?UtF3$-CcoZHpw;iYDbR{awretS6<F};6~A8NKoDj{N2Y|i6qIchaF~3ZdTj<)Ru%9rvhRvm"
    b"%(`r%t<+5q)Ig}XLdr!@yO|mErNFlwvP=*vnlpw#d#wvc{qERu6X81>RC-~2>iW1J0a~fSP+e4J;7koM3Q^{YMS2L8?&_2@{~}Z!"
    b"j0`v}t}wY^Zgu{zri)o&9waFGlfDO@#LUfhHL{Nc*FHaIpt?e_$UtKpVS3cL=3^0>NqCE$pZs?>E_@1yJ{W{?1G|6mNuFuWPgwPR"
    b"3C|q;5!B6m@u>+NoAFcmm`4ueKvU7?51)eE2je(~l6ij(1%ywbKmfkmA;_wh+%w5q0T+o#3(t1^5K+NK;!B0hxrZ};B9|ih+>wJ("
    b"$I78y?@;+kDjI{V;Cj)h?>B>eah@c!f&rBSN1?_{@;MHXR2IwRG$FgkzbIP<3KAGsA1&3CRsN}5$_wseApxO9iXv6Z-ZFW~^@3Cx"
    b"Agu)DQ1BBR2~1f6mmkic(7v+#-a}D7Btqn3_H9J|{hkmQq>@Qv!IWX&$Um@R7%Q<!3AbV}QreZBnmEkt4f~07aVwangJavPRlwCL"
    b"O3o_pDZUfH)u&!-7r5fHp{MF$s7TKSQC<G$f$VV5z+aj8zQm>J&3*8A`Ta2)C!@Z}Ps-30?suXJygWbjVf3=3sl^8a;QIa0fM%UD"
    b"x{2-Do)(P91WM1iXckEckjaAbfp62-DhIpz(N_Bsu>km&kH}zUPQ*Ti7wN9gHWQOcxNhM^dn)R`KIbXFM;D$}BG7tFEnjBqZQeiJ"
    b"B3w^A9oB=cCKC-fH&6JbW;V^x+$xEO!<gIk1C_#oZbnq4=TCf0AkQc20<^42m7y;|RKm-T{`Tb%{+zi1?f=2Kqe)JYFDeCIcRKAW"
    b"Lj{#OkLzx7uAf(o^>th3Uqea4P5%%_L(@dFAf&1!iLq$xQC*#{=Qt)T$?$m=4ca+mK+OeI7pr4!O-&hfo!G)0jNc)46O0Seu041Y"
    b"P&&vO8b*i_OyQC_bu<O%TJ2lIgQ;0AOauew@N&8~TLooYbD%)b5j2j)-#aO`D75l_wj#hFFkku#U!6E!C6D=-W40{i@%f>at-yej"
    b"m=Tns(8D;eDCyCE;fEjF2g{r-686t7q5YK`9Coe<k1tmgi&!F~C4mh;)EU|gh2AwE&1ca<g5dmSLz{s;Vb<S(3&JzwY?P?3A*Yr5"
    b"&}oWEykOO2T%-RY6R1MQfRp44UaET_UJ9U|QW%60U+z*JNTcxXrF<Z`<Bk+un9Y#|2UE6P1gc05i?$0sy#Ob8n$?cK%k%2eiKU~n"
    b"CRfm@AXKUqE!@)lX<S$;X0Xd(t2_l3Tud_V^hGH)$FyRQ_WEkRP!Xc$(nGIn440S>ao0Qrm%?jKsj|=r2yQ!jfE@5}E?JJbrvfFv"
    b"8ZQ)#1wy;UWPVsj?1!NXk0<1Y+DtFY4$nl7Ji6V{0J;P)6)3kRjHBp6_(AM7pq8O7<#&@QxHX^^ti@zd_7-r!^rsyID1OB$FO;y!"
    b"qz;7avqlKN965f@CmG`yg&WdaG$d)bD8$86>20ygh|r2_MNmnW+P~QwlYN)qOMaYful8!oANT?1X`EJsiI37q0cF}Zu8Af`8=zaz"
    b"H9)wuf(e8&skSmwz_ym-rTJUzuIwdB<Qf@@*l)r_g|{&EUVvWGOeC&o|0TZ=Xc>NRiORRhOOli*G9vu2Hwo~t#uo;hQdn*la9Ua6"
    b"t7U3pXPzAbY9`a9P<%CI0rITYn`?-*1qN3;LJS)^M(j2FO=`wcvr2y4d$;%-NDItXKGt@m0@GTI<r(Al>zK&|5b`u=e_&dFUE((Z"
    b"oX^?z$Y5Gq;hN358z3#xpR#i3%7wI005fGX`VXW<Kp3n64>l-5f4>jn!meDerSnsW7V(zIezfy<b7ZiXQTFvkv`~J+_O~AuH6zq+"
    b"F+KCg5EGNL5_p;sEcjAN|GsvXU`XeZgY<-0O{J}6Z>iK)6FVEE@gKlyVwZ}%d|tqcgPV@%0ai@HnPImFSS@BO_ygnstgswUI2raH"
    b"#v1~xx}v?#{|tM~rSOhPXF&YNdVtmM1nNMin#>H*RMd-3Ic`gEnw<!7dLrJAAlU7r?4Rfq5<(7{(>j#v8p&ZS!P7815Oj(&hfG9B"
    b"e(8UqQw%D))W}-8Kv8OPmh8Ls#hsWWoC9#VasYQ?{I$@ShUiKob-F<OtSyNmhLJOdfFvhqfjco1=U?o0GZO9usMUz-^v^2X>Fa~Z"
    b"8>e-8MQXll5D7~Gt4VTjXW&lF7MeLoCc>SXFoJo-UxE{1;sIAU8u9#KvJoXmGS`bcVMQb|jJ?nWG8Kvtx+%vLr@!7yAk!&1rnDsf"
    b"o-4^yYKuc+aS&|V&oh|<c3M#4VfFje1a_)qh0tF|qJm&2W^9mVmi5SZKjQX6H!dhpIMh@w?^*qZT8dx}CK-&<U%1}cD;Rrr13C1t"
    b"=h1}DvwRQ&I<YedH8bl~pc8BWN}y)J1)vj(&BB1qepom?dd5w6^&ln;W(UzT)qmJj211}zB=!elLIl)^^SeQMnOYp;S@WI1MTsB)"
    b"oU+YnSW@C`xnOp48qQ_~3y1mc^r&VjfNSeV%+{yvbJ%YNBxP86X2BI$!=O67>Z*~=m^pXL_)=%M%v1m?#(EW3cy~7WQR(L)M(_L0"
    b"Dv3#~CcF;H1)b3No#T=Co(nn=bWAH6R@1;qMlgw%nb(SuQH3%ey&#l^CsYvEWcO*<Gk$$ZELR8@P4Wq85r+5mB4DTAS595fI20)j"
    b"n~FsvQ3#Y!l~|^+6?zS;l1Nuq{4qL)ytl7V$6Rz8S(wP<qElZtj3M72jx`(&Pf3(6I>qx&#Mca4yHrF;SU@&VkHXkdoH+7nHio}X"
    b"3&!~5e4rE!JeU>pE<*0=4gr){egeie-X-bA*~w~$Yypy`{vR*K6$;nzhDi31=VZa#>pCoUr&yA`wj-?!{D>z8AegazkoS~lOg=pG"
    b"ko1D;1VAuPYoX{`<Htdto=ywze0-GBHAJM=N4kCv!y2HW&MWrB^E0#{(+ex2yF|q{!UGaqNQN2=YR1YB7dlH9{&{<%GjO5bC$@1R"
    b"`5Z1xQ+}kwou3b{M6J7v_-uXaRzruTAULYH0kUWQn9&`mV~Q}2k&Dosv(ACjF9$nQQ9!xnhYPzF5Fd<m<WL)O0U<s_I$-)8IT=EH"
    b"&gQ0AhqUJh@tH)7D2(bNK6wdHkgfKGd{~|MTm)?$ze1;Xh|}_ccfS4woQzH}PXO9_`EJfX$3FE!mOwrX%w(G1Bbje|%?u{!kthbd"
    b"^Y`m`Mgh?#)Rp}*+P+?AD2Fs$Fxv2S6O^+gt6o?4qJX0!&1eq4DM2~k|Av8^1^%3CIQGGcU~^*R8PRKs=;8P<qxPd#`ub;O_P4}K"
    b"u0fy+kY?!Ay;{u(iy#39$IZZ10P5Ib37*a$ltvS-u7d5NG~X{9q*p@Q+fW$O50nPW62&{d<T6O6m31EeR>EI?FLAk`V8*XmX?u#J"
    b"uLWdv5p1J#HeJs~!7p-RB`GT0_<&!MJk$o(nh$>Y`Wok<{`w>|&K+TV!NBxK4j6()aLCx(guncLH}IG5OTu3&U!uq_@!~IXj)big"
    b"iY7`M%-9(^y^G*4Okoh8M(!Q>i#*eooZqgm9gW{*{#QkQDz_}qI7pq9Y!f^S+J$VO2RHfTMgkZ)mxO<w?lN5T7Og9i@HFj6A;^Yc"
    b"NI|1veV3RaFg{XVnE{$?wNu5Ha$I2NS7RewhnZIro$2B_h<mVa?l;P-?yt5^SP$-L=hKcrP{4XT#vrm{J>^kSLyCpXyvPn}tqKR@"
    b"gX}aYRhxLU@sJ%dJIIXK>ESpVvsww6%EfVJ71RIXQpA>ntlNOrm)LufeA41MIrr(0Amtpcn_xXiOk`R=pBBmV?XyjchxL44qM@W#"
    b"Ky^`{7U`^bSgIKOJ*)>Y5B?+pfr9n8!kaTBH&V7xK$gImanQpLuz|<yxP&-l+tI(gEU~lHkhca<0x4cT#`T)c)&8UJxL{CGUgWxl"
    b"h600>8HiK=l{u|H#GTNS_0U4m5Pf~9LG))cHKV=cFu717sSjI1Tz<|^x8yqROOxbz#*L(Ejt2(is^aau=Lh-0BJyl1URpwaKxdH~"
    b"jEnQ2Tg8sgS>VEXl+IJfb-NbM1FmuI(FhTc+M%k<f%E}>es|io-y`jll=v3v6Gg_J2eXrv8TuD0^#xIqKEGTr2r(j=1~$+V7$n18"
    b"0%Rjgj3-Z1r4?@F27{Q(OeKZBD6~)U^#cr|P0p=GmKR_U24{GSjzDYFOyO-%BPR=2nre%%9TuWPYv6oG#(SeaXTT}PJscp`MSi}v"
    b"1nHPE3D6ijJ?Q70CY8;s=L`KXVTU1cBh=0@A=~B|d%dgz)7;uOynBKLDem%YFkx3ZF#GyBS<0Tt{M_Dvf=;ajfgIB_BRbS<z!enJ"
    b"5yy5`+*ucAiI)pUomv={HLl+wO|-6QD*pUpIuw)}*P#&UD^zVEc!nl3FBF8h3j#^tT38jJ;XS`adG>zr$J(V{hrJ)#PLzH1+WS=o"
    b"%$xCfGs@GyPY{3~%&<s<41;FLk$(LMjCj6&yh+dgeF+nesoW|EhQ@uGW6df$7g8)(7Mf0x&^TaWQEp{B?6I__Mj~6o0_@({;5dcn"
    b"xOrr-iWJseZ0j-*`DjHht#XHtVQoHe2wEvdUznGQEe#MpojxYc-l;rKAtELtCDPW^p&(dQ!zx!Q$S5@|^|k~rG}qXTg}DGQEI_74"
    b"I#IJ1MzvEWYiWh_A8Q3%T$LIX0wlUth*4~t(Ll0CZxPpk*{^{tLZwW){M8jU`QuFG4sxeLmQ-=GSMqZ&PlKedeV!Q%LBb6bL%|6J"
    b"BXt7~Kt_l-pr%$;41pPG*oa3kfg_QmrUl47C}Rd_==1J;;*LJCh8<wl6e5WzSVR7VDF(}hTe|~sLfwr~$5w26B(HU~p-4zo2T}1e"
    b"N~_AWR)s^skLNA&H@qGNFo7c?S~`EWvF8`)Lim#WY|q-=BXm!q5iyn=8uzz=n3_15Q;r}xAf_Qz;#3U#g_w}u!jR>p8ZVfwAR85c"
    b"6gnqN2by#t*|Mx<T7!txAp8zu6F>c|c1}Xyf-Tk2mXdb#&`5181Cd9uhW3Su0L_~Mxt!yuf*0JEk#|Y~AHk5qVGpxaCz)l{#Ym!N"
    b"3pn-k5uo=dyn(T-Mv}r#A&GSOGmQ%=u`3sh?=7+7A*Jn`AV4O+0{1YGOQ`dv@ABDXWULFCh&{Y;CMsc`+6H~e0z}{*dGelzsU;6="
    b"PPvJVJQ<GN1evO+Z)}{3s6hek*qmhF+0Xe&6ljFcN~}iEo-Eopa6$9VlN4hW*^UvwhRSkb6$y;<gijs81>1UcY%;JA9&s8v+iD)P"
    b"hs-~;D2#0{+QVK+f!cE*KttYf@IS+mAGC+}!oZF6#v7?7mqUzAwtqtK9!#tTzmD4-`}qlnh8b=oeZo9BHQsq_<KLt%La~5}kvC!i"
    b"J`I-nz=<hezz34{M3i|W(kN|^iR;`D;KO%3&!NZJU1Zh-%uaaa1AL&XtQG~Mgz`|5TQw^Pzz13^nJ%Ks0QkTotW??;??Ka=t<cmJ"
    b"QCZH?oGlP`l<rxDJ&VY1G*!0&tu1>HE~lt9N_%}|*gBkF(kmI;!72-~C$5s~>XYOr$FNU-M1U156QIB#I0rkfWs@e~UD0r_b`A{r"
    b"n};pj@UFKAP3V!eLkU1I3w0L$r7sk0lFo?w&=@-EBQm(A%w?=@6u`sijXo7v;iiJoP2hq-$EOEq;?lL046P`x{|)ev=}YO1V{w2v"
    b"`e+C`v$>N0mKp)ATJe{|LT|`3p6oi~KwT19PR|mVw17F#8ZmEk^1Q(usIyR;+$aI&C<G3x;}V$9{<Flc>BWL_VL2PY@;Nmr4Fk*h"
    b"{#?RxaF%6g>nWMAoU?$Z{G^tiE3h0sCCBYD{xTI;3v7EnpeF`kIR&NpCIu^8_JI6xiauZ6cSk{9O2HBtXoP>>=YhCT&evN3<zOEx"
    b"?vY(VgxkDFYpsjhP!)nX*@sKG4IZ)#FO$U&#%*xaZICm^&FCtynh-@hePfx#zD1I^H;EKPmA)Hx@Kp=J`jw7Wg*U*>d7c*FNb{T#"
    b"lm^5-oyE%{Pl3{Wzl`~p0yWa6K^fOSkM!@&Pi4}ea2iAmWDuIBx|)b`gF_NZ(+-@5yR)SH)|)But$~2|xQS<rV2Fk`*yd7;l15w^"
    b"x=Gss@^GuH$gE?_n1JqRgkiH*>x_i8LYNTHI<AIjFgL6shKE@m0&>hElJg(81_{`~ZUC!2KL&az_X#W5S66gSaR6)h&njP&DFm4B"
    b"HS2x~vJvRk6ChKN2&D7Q<de$UMJ~q-L<&5#13?mN80k&pySqHbjSoqrWrETIVgG{>6Njo%p9T1($S+VMPv<#OHj`emsbh|OZr7hK"
    b"pOzu)??z-*EJ4{Ff-r~r2a=eq;B!Pq$-cJg%VMtVYv(YoLxk2H6xPHcsI8k>PRM593RCnJxQ}Ihggq0lYZ3x(z!M|WU&}$dp1<Dk"
    b"oHc*FOw^bO`4MM<|0fZvP*31!7A|&h6%-Z7jc)CUc(Ux5;M1=_GsySFi+xH6-=2sEcXN8g5otdFGnDHJ(~3X>;WEgZu=I7PtZ<pn"
    b"x&CB5@7(;@=P`<Iidea5i+tH}D#Nj$Kd1(Pt|0`v(jf{p=DtwIV(6L_XE6vfe56FdH|TG%ziI(A2)<!ZPQW%!uMfUqBgb7Z-Ds&~"
    b"q73`V2#86T4nr*}!W1@H!gMye33k`3FVSuXpBc}dn3JiYD;wZQnz9S(uzxUNjd*BbI<Rx(b=cMmoXT>IffQvFA&a<k9#MALX!q&z"
    b"&aT09fo;}PL;K)iNr{*_#79)w6&)@D$NDro%JgPrwVvx;W8!ok-nyRa9n=gW8ODrvo9VB=oXRj{j8bP0lfLy|*J!OJTV?jNpJazm"
    b"jG08FA_&v@{#!X~%WNp3N#$?H^G)d3B|Z!0`TA3-cu1=yUOQwGC1&@ah&={zbcc8lHDVmX%>y_{zOs@X){6!)=)vi+&i=Bc5HdOb"
    b"D!tSwSf)g4(Y;<YXbV{zRNog3`u-P?B7R@8{zo^8<mwmvw3E`C&Vlj?e%gBAkR|vMv9k#od(XkpRmxM51w!3{R4L_&S?ej{+6{x+"
    b"f4xi|0EL02gzxPlL1+2WE)e(7t~zHnClk&9+}P~EWbmO5Qx(vm^QENCZ6nZ}mA}^*4KIPKSctZKH8%v82>cj=^*-53-!JUnUjrph"
    b"VPj*|obr|DU`EfupTf0VP|#n0`qxbn6hwOpUAm9!6_+)dX+pUpd|p{AM2_J=6#iFWL5u~EQR2*bu^@cAaG&b&QMxFDOufUp7#BC}"
    b"?TK^l;k60+!~8WVwmSqn(%~wKB+Ow!e;`SL`-j99^ar~{0HNBRf86gD#xM?R^Hd=%l%#}tSM;1q-M%p!icB0hGz{`3xL)Lf^P{#4"
    b"<KPrViN8Y40F2Xl3FBTLhmFV;;wwkH26g9qpZa}oWn~3X`jqonOs19M&(28(SqLYN_7Uu`m6RPO)MT<@G$p_;)PYU5{*3*hF4t=^"
    b"r^xuBdB_EJ*o&(SBKrk)sK)5-;-drXd|#5+1yWbkChGz_NWtOt?<@6@O(Xm#?!*g6g1EKYO}gna;QY}P3)q29$u!gKW<fNccH-tB"
    b"$rlsjod8E9;lXRVhBFl34ZFwlQ}<A7f!Q#M1G9+wN*y(7B!Z|{+y^M;<lH8Z+<8G8ls7}9gmx|F#9_x!WPA{s#3y5I1yTi3gd&XU"
    b"dtWEGii06XWN_LObCX1uI0GTz00&3G4b^vf0QHh(3Z4<O_w!pYe_^tM)4&trFa}%5SNjv<utKm13QSGdOO^hMGvv9&HNcn>d9?ys"
    b"7=UdIy5q1A(DJIO5a(>!?X%|*mimwu1W)oD^ShzEqN2<ccJ1nE@ZW?ea)SebRpctUa6$XPD!=9_c8vR!X4m^|h%a8ka?Fqk(m0d}"
    b"Pd@XtDIlMjpz%^dJ?A$}>zKBO(i6}GqBpA`7UGbF?yqfPD7}W{r1KMA=ePFvAJSVxAgDEb>lh!S|HC2wS-)vK<Lt)g>V~;6%<Mpb"
    b"usd1~Nc%t}_*Fo!^Ow;%^J_#TTQ~F$M5sjO>DY>$qIv*xFlv&d#eqs(q6S4(^R+=w!F~8JoU&y+uQz6mQ|Xf96LIwGX3f9GWI|Uw"
    b"qXrYK;r}L8&DrU2A;;A&l_=d<JXGluYLG_XEKah6$zDxnNz-2=$b(ACp*14ssHn?4`>>T_EIS$IoW)n%tur3aqEqr;%d{12%HT6m"
    b";o3Qp?ExT$hj;~ce%8h&SEXV8Vn~|4h;%UG)TV<z&T<jHpXEtE9JKHUXIs4rI)mem3XVTeaBB^VYy@SK6R<oRZ;q{%MRS>0()p<a"
    b"=Hlo%U&P9iJY@H|8AkKN`7~aTr*IaVB3TN9K;!{m>(pdgf|9{N@qp^1n_IGa0L2JIY!EF)7u8-8V5c0Nouo4$kVeH`nwTS#CJq^y"
    b"tPZVv0F5ex6?N_5|3*WOSPCob>GbZRxaU*uB<hhFyf?*!g6YsnRSz1An&T{UQ<+5R+VuEUQfphvfx%K107q9pC`F{#N!Bw!rS<0^"
    b"AGnAw*{`nbYY>G~L4bt<xrV-`3c*!?v_GFDoq)XB+^pWW#JjPPF&^}BB8fN0I)cF1wgE)S#DauO3%A>qG-U4KP*PyOMsm!x@o>m~"
    b"R;prakpz+f=BY1rUzMFWk%FH3sO;lAV1<)RwyPxB6RgDKYIsaZv?bIIJbei+FM*LDUcsCfv`hyEwsU9Yb{xR3`Jt?Y*>?e_aYT*W"
    b"q=F_J96b5<SA>)sFyuVXu~FegH|(`V4ev_;cl6Z64@JNdgAT=#6QUb9(OLJzUiB*1c4sr4A9E#PR#+RXC&eN1ER!!aFE%r&eAia~"
    b"RyfU71|h0K!&r{YI6UiMuR4GT7bHS+Y*UhMf)Wb0sl7Jc1f|owoH_yDI@`lhm7|o!dA`*Prfm8AF}YB!igYGxOoy3*Ss-M2Qg~BP"
    b"o}Id0JGjE<B!jbB-3xS5m$-bBqcozBh)v)&6@zt+XW+a_`;_sGM*j_^R^hvm6g9gD3#g`I-xcP9-xwyK4sG)A1V;}qt*$6O499mX"
    b"wojlA#ekXQo@R{=h@=!E_J<VWLMk!!MlOa^Xmk*zH;+Lf?O+7SDBR#l<A-K})Bt;=xJRlDUZq7XG=;Jtu|_Q2EV{qvUt|4QaRLw`"
    b"wZTS*-7gR#Juy}YdtVzi#u#U3<NfCB*N5%=*r*5a&$K-pNC?AI0)gs&K5R895?-0a7YRX}hmmrZ*GE7hOnD&VotOJ(1PTGCW%{&X"
    b"AnN#G5P2%hb93P*I3wu4p%66Y5X_o|P{KwE>;tLY+QUXBK;J2pLpuA<#G#3#9V2|_=}?;gzCyCB1W3@BcK{=mfd_(H`=Kcr2DeG9"
    b"q)Wai2xm_g!Ouo#iV=c#%pqWdOkj|&w;wiuMKgHaB0xc^yfe;b&E_N&L^)T`U%|)I1x7H2sxm%r0gQas*2P7#tns>(vVn_$5aNDn"
    b"lEmB!hrxyeiMMM6ln{&g!Vcem;UeevCW5b6p@f`84>+lH%R?5KrU@TINE(-DlZR4dJ9GAnf^-5FF&CdH2jr2#JLFGgFEaT01RznL"
    b"MeI*j5klB-bgh!1z$}{3&UZusNkxGg6KkIyGL#Kv9Rxe1HfIH#0u|#lYULDI21FY|_#nLZKrZ0nal9LSTVw(-CemJ}9Tw=~{6b1}"
    b"3V?u|A6hJVnsuvPg;O|GEJK=}5%dEbj8Z#%&D4r5!g<iAYW9zLm$I%w=+?zIFriB#S_yxE2oKD|w&~Xpu}%^xvyw1P6|hjrbmX+!"
    b"Auxe6Op`Kgim_#+3xNU@&xU^6MyF8G+4$`<R>c}RJ1A~f^~y1{PPRf$)|F#$4$R2Y3m-65w&(eP?&5Jtg3>5iPG|VjE{4D^PrC$m"
    b"(;kNK^#KJKFpI%25%R0A346u5fHC#_f4~8(nJaRP4>&-_g4VT-FioBiREws_>oU@r?`t%K?(E7RV88;Ibj=b%P{E`;+gT!&A0i9p"
    b"C7=iwSP1PIsZi$&_54QnQr;5qF`pyX&y(OOFMgaD^QGZncgx$AeCOh_;3$gDp01WOy6;RjaPMj*e+;-}+rFpfjCXWTo6Sy6+S<6I"
    b"dxRPg-&XXu(qmvMnc<VQ5NU{Ap#*@&bUfdo{8$13VG9PBK&LI%5Mkjl<HoR;Y*#9)u-lUQ1(i;TfK;Z`5KoE2OJN>T)V6H+Am>2t"
    b"Z_=zPXGzKTLp<>N(_yRBbYh&x>{O`x&Tet&q0&n?IArXv^CjGoa2JD45_u)^*80B2q(`DD*m%J|XRrzZeT<vML+Skew@Ta~9hI+!"
    b"#^H@jLCvtg3IkA&OaaxEJrXY@&r&S7vrz}59$^_FpGB6+9?OzFO$|4x&;9RqiL7NswhanZW$vBF5IEpo>Ue0g(Ez4<{+jeL5DE1d"
    b"YBGTRRctxG<M$P245+*-rpIQX*YWe5d_&X?<7tO4rYEMjO+b<J34Z<uPaw}S6BpChVeHWm(k?`TyqMGs>DU9_T-8c=%!+Ji4gpO>"
    b"E__Mvs1=ecG{+Um>P>>3-+w3~HHzJG=id$TUIoZy+z=yKrOHe^ydtKL91z8puscSGcvIlX#CJOgo{q6+{z5ritXF7zMIuinW;O>Y"
    b"pALfkoWQOfQ&>8@Z0BB&Qj<K46mHidMvI9qW4$T=h59DC$k1Wo<oqVOU#~jLc4KMZOE?!Y&;_eQ;<9Ib16>TI@CmlW)dO9WLaSQg"
    b">hUd}8Rhbm#LK6DD_0%X71)Bbd|V4FrnmBa!$kdFDt~b7!6sw%H_(Lw%57cgW!*#RqUnwpXp%*!e6f_d<|0t3f8Rf(KLtvsbk)AJ"
    b";dn463_TQ1OHdC<dT60)I6Y27s-~=zb#p{;HaS%`^O`sFg|AM96Fhy+4rm%P;H6;~1QBr}Xxp@Th>5F+XnsexU%iHBw*?{|&c+|d"
    b"qz(Tawf=`B&%lw>Bh&%RZhxGVk0f81K;a1*qer<U!^6WuBi&$+^HW=UwS#)y7)$jmr=Iv6UCazHo#v$OJA=KI@Xe*qGJoF+SoF0a"
    b"XA|iZd_h)G{65<*5gxAo-WP~|{r(IhiT}PA5@M-hh-}m>vRIyC5<bHxS>F9zD4Kx&?h)~Y{Mrwv6I#vz-E+QC@r#J7xnIKjIfN%e"
    b"5V(@_jXEV;rX{$e&Se83tepybN++h(GZPBmLGPCe>Tr)-_z7^W2N<Fa^cX@ZPpF_Uu9}gTEPo#V>BQhm4KMlRi)sV*pEjm0&I9l="
    b"CkUlZ3;H>dzb*sp8r4410{%{%*zCzQKcun#Q+w&g%J3hLc}@pqgj-wBN5`I)feNu{Il|s$5J$=re2<`>;DRjg3*^30XEA_c>ecv|"
    b"Au}bBmT@g$WFJ>ii3#AKF{(9)?C0kYsLW1&T944(Ahl1YXgH;utSXHe(lD{*;G|z|0+4Z&L7{`&IbQ#v+u_VO>ytnY4b_5_4)c&S"
    b"05a0Yz9U%77<h<5)57L#%8MM$*M?hGV@{4VtcV|emQM`=JCjT4TXMJ!iGxl=_Sr1tiLzpd+mI9D1vWkEhHuUm)N!XBCPl(MsQ41V"
    b"RqB2siY*Uex?v~pALG3BAEYD<5^?NK9=ua{uJilwz0orGwKN~6rE@qukLmJ@<ya#ziyUnolc61J!0;z)*7HcJL;N;R&rdR1a|0to"
    b"(SmGET|grnS~Fo5IenCdm;5v_J;p2wy8lKjZo;|HC`NEyXqhF7R*F{k;3>mOUu=J@Pr!D*uN@;_^rQ6i!X=U+0|vpTaX*h;$H~eL"
    b"O%vq<;~q}IX-Uy}f2t6$PL%wnk83<k+%FLj5I$_mv{*q)ZLlcQ_M5`U5_40O7zmoQ-<B<0Y%v~ScJDZ^0!@<$L*_#S;OcaNb5BLW"
    b"kQf$=6__NGR7~!bD2(IL8$CCCh&n^Q>BYtH85t`IS6~;9Sv5iiF+7*IQuK7S!ej@{J`eWH?qX{3>A)t&V`!ldwQ!*z=?JT)9SbXd"
    b"SZocPKk^X`4!)A16Z{asvxpPP`kfNd@Q!hWNnaV0!Qmm<ES!^+DFX`LJhwal0^mHxl@NXIa8^bGonVe2&SQ22AV8|Cy@>F|Bpe8t"
    b"+j8mxYSTvY)DkXi@1%@}*P8O?jKq5ujl7Q#5F34KJoQB1A{T3x2}y&7ff-gNF+CmHXw<de(P&BZw>eVhI)fEXE#wvU7V2ok#9B!<"
    b"c!|L$4<cC$ri8;{!IcXpR=aagHh(a5j}$fcBn2M1wLQ8-00#xDph$Y$oEWdj+D-w4!D*i{_=FkD+C4vtLnNSC!Jar9m_kq9;Im?~"
    b"%7X9^W@z;SO_DE}BOePr82k&>?aa7>1->QY!6{PqH~*6b4n2VIcE2NoPDZA3BtPBvze(U{_uuT^%+f44lnc*dE{*xrt}&k^1qiVa"
    b"!iLMq-Vm^|#$VT7N17!@R+r(8mgchnN(>_rLU0I}xuv0EBv(N4Tz7<sbtxP)KMoopvg8()a4Y<Erd=b4Y&O~*AwoUJ33k|+j}anA"
    b"DH0mKNDU&jAS^;-YNQ|#RKz%bmxvrcH3-fQ=V<2KZ!z^-GQ?R3L(NWBuBOBxoH^m@f+0y#2bE1c-Wp1ChAq1A;0nV;z>I~VtEc7+"
    b";+TOVMq6HsIJPhg<|i($W-)B}zJ%DCNZT#flXiVp$n#EElb%wh#3b(QUySY-561Og8OY{gmDCjDu%%$7w9S-A|7#w`#zZTUQCQVG"
    b"`=Y9#F9Vc~aoYJNqSOue(&f&+Ds?9z8#@@PQe3^KxxLxf=XuW0V1#yD=;lp<)12$?SFZnf%PnFSSyh-Rq&uiOH)4u5SG`MUP=!$k"
    b"w-&F-H<Q9Qjk0FPtb~~qW`wjYR5s5K<Lgn=XsO|DfCp0ept^d%MUh7KhcU(XzoOX^7U2~eH%lzc3xvi5EiSUI86<6xK+LCWdV{3D"
    b"uXXIm(RP%Zsvw>n)N5M796sop8YLXc$sy`1zo`)?hTKIXp0bKmMa~47W+@1B6isY+8(gP6Bkaj9k1Iq>oWRAuUe@;4;h{+qErNXL"
    b"+8rb{a`YHvx^ohdkBOT!G5!$e?h&2>?*Ikf9WL?v;-!?G_LM<Zx1!Nf&{fU`^>xZo{llC9J;;$|ODq<#+DxEh?1I(HXWidH((eO{"
    b"Y@<H}R~tsH&p~0~y8sH{2^21?h>0fj&wa;D(3<G+c32uT<^f9B0BpTeBN(7tzU<dRo8o6xpxo;nvHm(-H6vn#UC+T+O$cuAz@_Cx"
    b"r{&gx84*6b*qQYjJulNAhT0Ur;|JdkkqqS1)qdC({QhU*wh`+BxED8sqaQ&D4||Ql4nwowMa1a{&Ot+0N#IlDaVEJ5ofQVzut%$%"
    b">tCNlLyX^r11!=%c&`+!x`LXe`kw<N5gOR<c;fqI8k9l{*tuN^KdUq;He|Fnu)s_k5GMx>PGg7PUrUpLubbqi|HoHQXWllQ`N9An"
    b"!-~l`!2}rErm3zIoWdj|mb%oD5T09Dd_sYlqPiic26;470m4NV(Hi=KV|c3ANU)4JK*7T82&&*Ee)!H_V;w3-61t!a#>u1Aqu)o8"
    b"O@N_%5FMB)kJ@w6ZemDqwsWm{RyJIi$*@ygH4g$HFbx<+c%@YD=ch2)s9<CW$eepvc8>Af0sw`MW($ESWfLKhlM}N?kF=6Z{y{j;"
    b"uU+K-tQtbCKe7dKJx;0S93wQPunbOVOhBZ?T#Hi^WDR2YB1%}e94?kcoND}>ZNtG9Lt+Z|fuv_I{0-r@5s%eij+8ifhb%7evx8ld"
    b"!m;7((Tk_U0e4JKjh8S(I%hI_j$*(g*<qpN#Kr2gVPi+uI6+_-)e<U#@Oxa%Ilw(#zl=TWbt=Y!5tm#Hp>1=FSMfkptU$9FqV-c~"
    b"$anqRUI8+}(&~(>dcIm4(f$d*<=HP1T(#)W88vS8N%$yKt;zF6rHi8ptDrr0Cv=WSmcb8m-yO-dMIl&JSEqz5Ihc=*?!e%hu`y=V"
    b"VSuc}RFHic=w=7)LH$?iX}2mmOpwWZ<y0Zyk$u-P6Vbe?Qj$BAyRqWcjYF6I5Cg(zYJ65b+}%@AHc=plX15CYq$6pP7QwA^_9t7y"
    b"QdUQ*#62z7Y7oRIH1SgHOH;QJ;&|;T+|w=r#?Aa}3{B46z{TFyheg@27)Nyt17jITC69Ya#~44S@I@|5_JauTWq&iH#aDV6tqssS"
    b"Vb1zG;0g4~+43TO<mkr92tPLje1D@|(PfH+Q%n!$iMSn@I)<SibGpo!#BP&Sju#C+{n-Z~l!eJMBl?Af-h%w+Ub$BD%n-zD1Q?$J"
    b"(He1O>dEOSN^rSw*oQK=+Wmf16X=^D{7r^DR?#yLMpLAp1L;)_Z9SBk%;B|d`y^Qb9Nz&ww#R^~I(wZ9u(Q0&O8-vXNqM=V83(q+"
    b"f)iti;ot(K1Z62Dl_6J;s7@X_oIA0e*6vDC+byhBAgPt|h^yrs)Nse&{%v7e5hRvrEzhkM)e33}U8<ZZ#Fsj~J3a>lduMm*MOm^~"
    b"VV&2FM?L}wf(Gun?2`73bQE06K<UFVL}Cg{8++Jf$(A4c0PL;keWMG97%<4~-obojh$KTu%7<!7;*g?^9EC3WEA3MHcX!RAQ%vfz"
    b"C%c+!khv~BoDFFIv$+QMJT;2u+A*G_M}}U$@cV2oz|OM8?E|I+iOe%7HL}SAeHr=o!@pl7#c&Z@y;3FLMi)Z)X1<V3&6ni%`@_L4"
    b"Ir|r3Y%(KN&&`cN39#9^T*z(#a*Kzy%XB=#^{|f^5S!+6F#Y~Z4LrZDb!EyH?LF1F{x(bf=etp)(wLDNdddMCh>q`9ZH1Aue@i{D"
    b"PbS90?@y~H7LgsoFhQvQtBD=|brs=vqL)8U%N>!^H&P!Gg>;V1{s<0Rrxn7_9{NJGiEz0aka&JtLj2q&1Nz}vhT1&*CRwcOYUz-P"
    b"AmrrWdNzRPQ6Zo>$q%VMz1BJWm=~|zB8eO0zOQSzk$is|y1c($mjxm)<~*x#ev*yoP{|lWDHXPSaO03WL$<2rHhu-u$ac10Ab{89"
    b"A@Yv@-j?q7b^&(y2ObIaR9p~K5-*d!;)4uTUSKAG3~qPWh56ApCCrYtOL5Lnq51pph^vZU5UEB^RK6yJ4-X#DGq;j|?PXbR^R(-y"
    b"w+R{>cFBKas8xs($o{eoUoagK9AJ^5#Ov_t03eRuu6^%~YVJM{|LyHyRpL(-Zd45-1hq&aa%Q|n?tH8S^4j};SpU!MS^Zi4`JdZ("
    b"L2iM8A9@J6x&QhU!l}Pr1akIuX@iO?b20}xf<}xVj(a;=SiG%2DB4sbhvJatjO@`xMk~{c*I@w(ORhL0P~$(IM@GFBRyo6_+}mrF"
    b"e%@XF^M6a0lr{"
)


def check_cover(system):
    scale,labels,cells = json.loads(zlib.decompress(b85decode(CERTIFICATE)))
    need(isinstance(scale,int) and scale>0,"rational denominator")
    need(len({tuple(k) for k in labels})==len(labels),"distinct row descriptions")
    left,worst,weights = F(1,4),None,0
    for right,entries in cells:
        right = F(right)
        need(left<right and len({j for j,n in entries})==len(entries),"ordered energy cover")
        prices = []
        for j,n in entries:
            need(isinstance(n,int) and n>0 and 0<=j<len(labels),"rational certificate entry")
            prices.append((labels[j],F(n,scale)))
        b = system.bound(left,right,prices)
        need(b < -F(1,16),("exact upper bound",left,right))
        worst = b if worst is None else max(worst,b)
        weights += len(entries)
        left = right
    need(left==49 and len(cells)==25,"complete energy cover")
    return weights,worst


def main():
    group,classes = group_and_classes()
    check_design(group)
    representation_check(group,classes)
    end_ranges(classes)
    system = System(group,classes)
    weights,worst = check_cover(system)
    in_window = gram_sanity(group)
    print("M12: 95040 permutations, 15 classes, 132 Steiner hexads.")
    print("Induced dimension 5040; largest nontrivial transposition eigenvalue 4/11.")
    print("Energy [1/4,49]: 25 rational cells, %d graph orbits, %d nonnegative weights."
          % (len(system.reps),weights))
    print("Every cell gives sum_G |A_g| - per(A) < -1/16.")
    need(F(-99,1000) < worst < F(-98,1000),"largest certified upper bound")
    print("Both end ranges passed. Four Gaussian-integer PSD checks; %d in the middle window."
          % in_window)
    print("Absolute and signed dominance certified for every P >= 1.")


if __name__ == "__main__":
    main()
