from fractions import Fraction as Q
from itertools import combinations, permutations, product
from functools import lru_cache
from math import prod, isqrt

def ck(x):
    if not x:
        raise ArithmeticError("certificate failure")

rows = [(28,6,12,768,1,3), (17,4,12,256,1,3),
        (21,5,14,384,1,3), (22,5,14,256,1,3),
        (23,6,16,1536,15,4)]

# Outward log bounds for rational arguments >= 1. All logs used in
# the grid are rounded back to a fixed denominator.
def smalllog(x):
    t = (x-1)/(x+1)
    v = t
    z = 0
    for i in range(16):
        z += 2*v/(2*i+1)
        v *= t*t
    return z, z + 2*v/(33*(1-t*t))

lg2 = smalllog(Q(2))
def logs(x):
    x = Q(x)
    ck(x >= 1)
    j = x.numerator.bit_length()-x.denominator.bit_length()
    if (1 << j) > x:
        j -= 1
    z,w = smalllog(x/(1 << j))
    z += j*lg2[0]
    w += j*lg2[1]
    den = 10**12
    return Q(z*den//1, den), Q(-((-w)*den//1), den)

def flow(x):
    return (1+1/x)*logs(1+x)[0]-Q(79,50)

def rootup(x,n):
    den = 65536
    y = x*den**n
    lo,hi = 0,den
    while hi**n < y:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**n < y:
            lo = mid
        else:
            hi = mid
    return Q(hi,den)

def analytic():
    ck(sum(Q(1,j) for j in range(1,257))-logs(256)[0] < Q(29,50))
    # threshold tests only need log P/n, not exp(F)
    fs = [flow(Q(i,1024)) for i in range(1024,4097)]
    for n,k,d,K,E,D0 in rows:
        s = d//2
        ck(2*s == d)
        ck(flow(Q(D0)) > Q(k,n)*logs(D0)[1])
        ck(1-logs(1+D0)[1]/D0 > Q(k,n))
        ck(flow(Q(2)) > logs(2)[1]/n)
        num = n-2*k
        ck(s*num >= n)
        ck((2**k-1)**n <= Q(d,3)**(s*num))
        idx = 0
        lim = D0**k
        step = 512
        pow2 = 2
        while pow2 < lim:
            for t in range(step):
                low = Q(pow2*(step+t),step)
                if low >= lim:
                    break
                high = min(Q(lim),low+Q(pow2,step))
                y = logs(high)[1]/n
                while idx < len(fs) and fs[idx] <= y:
                    idx += 1
                # Last cell can alternatively use P >= D^k if D>D0.
                vmax = min(Q(D0),Q(1024+idx,1024))
                budget = vmax**k-1
                if budget <= low-1:
                    continue
                ball = min(1,(rootup(high**3,d)-1)**s)
                if budget**n*ball**num <= (low-1)**n:
                    continue
                binv = min(1,(rootup(high,s)-1)**s)
                rem = low-1-E*binv
                ck(rem > 0 and
                   budget**n*min(1,high/K)**num <= rem**n)
            pow2 *= 2

@lru_cache(None)
def cyc(l):
    if l == 1:
        return 1
    best = 6 if l == 3 else 1
    for j in range(l//2+1):
        for t in range((l-2*j)//3+1):
            for u in range((l-2*j-3*t)//3+1):
                if j+2*t+4*u <= l:
                    best = max(best,2**j*4**t*6**u)
    return best

def parts(n,t=1):
    if n == 0:
        yield ()
    for i in range(t,n+1):
        for a in parts(n-i,i):
            yield (i,)+a

def stats(g):
    n = len(g)
    seen = 0
    fix = 0
    ls = []
    for i in range(n):
        if seen >> i & 1:
            continue
        if g[i] == i:
            fix |= 1 << i
            continue
        j = i
        m = 0
        while not (seen >> j & 1):
            seen |= 1 << j
            j = g[j]
            m += 1
        ls.append(m)
    return fix,ls

def overlay2(g,h):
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
            for b in (g[a],h[a]):
                if b not in S:
                    S.add(b)
                    stack.append(b)
        seen.update(S)
        v = len(S)
        if v == 1:
            continue
        if v == 2:
            R *= 4
        elif any(g[x]==x or h[x]==x for x in S):
            R *= 24 if v==4 else 4**(2*v//3)
        else:
            R *= cyc(v)**2
    return R

def allperms(n,gens):
    eye = bytes(range(n))
    tables = [bytes(g)+bytes(range(n,256)) for g in gens]
    seen = {eye}
    todo = [eye]
    for g in todo:
        for tab in tables:
            h = g.translate(tab)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return todo

def psym():
    def parity(x):
        return x.bit_count() % 2
    def sw(x):
        return ((x & 21)<<1) | ((x & 42)>>1)
    def q(x):
        return parity(x & (x>>1) & 21)
    pts = [x for x in range(64) if q(x)]
    gens = []
    for v in (1,2,4,8,16,32,5,20):
        gens.append([pts.index(x if q(v)^parity(sw(x)&v) else x^v)
                     for x in pts])
    return gens

def field(m,poly):
    q = 1<<m
    def mul(x,y):
        a = 0
        while y:
            if y&1:
                a ^= x
            x <<= 1
            if x&q:
                x ^= poly
            y >>= 1
        return a
    inv = [0]+[next(y for y in range(1,q) if mul(x,y)==1)
               for x in range(1,q)]
    return mul,inv

def line():
    mul,inv = field(4,19)
    return [[x^1 for x in range(16)]+[16],
            [mul(2,x) for x in range(16)]+[16],
            [16]+inv[1:]+[0],
            [mul(x,x) for x in range(16)]+[16]]

def plane():
    mul,inv = field(2,7)
    def norm(v):
        t = next(x for x in v if x)
        return tuple(mul(inv[t],x) for x in v)
    pts = sorted({norm(v) for v in product(range(4),repeat=3) if any(v)})
    fs = [lambda x,y,z:(y,x,z),lambda x,y,z:(x,z,y),
          lambda x,y,z:(x^y,y,z),lambda x,y,z:(mul(2,x),y,z),
          lambda x,y,z:(mul(x,x),mul(y,y),mul(z,z))]
    return [[pts.index(norm(f(*v))) for v in pts] for f in fs]

# Gaussian rationals as pairs. Sanity tests use an exactly normalized
# Gram block, and round ABSOLUTE values upward, not real parts.
def add(z,w):
    return z[0]+w[0],z[1]+w[1]
def mulc(z,w):
    return z[0]*w[0]-z[1]*w[1],z[1]*w[0]+z[0]*w[1]
def cj(z):
    return z[0],-z[1]
def dot(u,v):
    return add(mulc(cj(u[0]),v[0]),mulc(cj(u[1]),v[1]))
def absup(z):
    q = Q(z[0]**2+z[1]**2)
    den = 2**36
    t = isqrt(q.numerator*den**2//q.denominator)
    return Q(t+(t*t*q.denominator < q.numerator*den**2),den)
def permterm(mat,p):
    z = (1,0)
    for i,j in enumerate(p):
        z = mulc(z,mat[i][j])
    return z

def sanity(group,anchor):
    n = len(anchor)
    pairs = [(i,j) for i,j in enumerate(anchor) if i<j]
    ck(len(pairs)>=2 and all(anchor[anchor[i]]==i for i in range(n)))
    four = sum((list(x) for x in pairs[:2]),[])
    blocks = [four]+[list(x) for x in pairs[2:]]
    active = set(sum(blocks,[]))
    blocks += [[x] for x in range(n) if x not in active]
    labels = [None]*n
    for b,S in enumerate(blocks):
        for x in S:
            labels[x] = b
    local = [g for g in group if all(labels[i]==labels[j]
                                     for i,j in enumerate(g))]
    ck(anchor in local)
    for sgn in (-1,1):
        V = [((1,0),(0,0)),((Q(3,5),0),(Q(4,5),0)),
             ((Q(4,5),0),(Q(-3,5),0)),
             ((0,Q(5*sgn,13)),(Q(12,13),0))]
        mat = [[dot(u,v) for v in V] for u in V]
        pe = (0,0)
        for p in permutations(range(4)):
            pe = add(pe,permterm(mat,p))
        ck(pe[1]==0)
        r = Q(20,29)
        P = pe[0]*(1+r*r)**(len(pairs)-2)
        w = {(x,y):absup(mat[i][j]) for i,x in enumerate(four)
             for j,y in enumerate(four)}
        total = sum(prod(w.get((i,j),1 if i==j else r)
                         for i,j in enumerate(g)) for g in local)
        ck(1 < total <= P)

def basic(row,gens,order):
    n,k,d,K,E,D0 = row
    G = allperms(n,gens)
    ck(len(G)==order and len({g[0] for g in G})==n)
    fixed = set()
    tiny = []
    anchor = None
    full = (1<<n)-1
    for g in G[1:]:
        f,ls = stats(g)
        m = n-f.bit_count()
        ck(m>=d)
        if n-m >= k:
            fixed.add(f)
        if max(ls)>2:
            ck(prod(cyc(j) for j in ls)>=K)
        else:
            anchor = g
            if 2**((m+1)//2)<K:
                tiny.append((g,full^f))
    # Base up to conjugacy: find a k-set in no nonidentity fixed set.
    def good(B):
        b = sum(1<<x for x in B)
        return not any((f&b)==b for f in fixed)
    ck(any(good(B) for B in combinations(range(n),k)))
    for i,(g,b) in enumerate(tiny):
        for j in range(i):
            h,c = tiny[j]
            if 2**(((b|c).bit_count()+1)//2) < K:
                ck(overlay2(g,h)>=K*K)
    sanity(G,anchor)

# Extended binary Golay octads, bits 0..22 in cyclic polynomial order
# and bit 23 the extension parity. No enumeration of M24.
def golay():
    gen = sum(1<<i for i in (11,9,7,6,5,1,0))
    words = [0]
    for i in range(12):
        words += [w^(gen<<i) for w in words]
    octs = {w | ((w.bit_count()%2)<<23) for w in words
            if w.bit_count() in (7,8)}
    ck(len(octs)==759)
    def bits(x):
        return tuple(i for i in range(24) if (x>>i)&1)
    def mask(S):
        return sum(1<<x for x in S)
    bs = {b:bits(b) for b in octs}
    owner = {}
    for b,B in bs.items():
        for a in combinations(B,5):
            key = mask(a)
            ck(key not in owner)
            owner[key] = b
    ck(len(owner)==42504)
    five = tuple(range(5))
    src = owner[mask(five)]
    U = bs[src]
    outside = bits((2**24-1)^src)
    pivot = outside[0]
    @lru_cache(None)
    def sig(b):
        # signatures of pairs outside b, using tetrads on b
        W = bits((2**24-1)^b)
        v = {(i,j):set() for i in W for j in W if i!=j}
        for c in octs:
            T = c&b
            if T.bit_count()!=4:
                continue
            for i,j in permutations(bits(c^T),2):
                v[i,j].add(T)
        return {ij:frozenset(S) for ij,S in v.items()}

    def maps(im):
        dst = owner[mask(im)]
        V = bs[dst]
        W = bits((2**24-1)^dst)
        tab = sig(dst)
        inv = {}
        for a in W:
            iv = {tab[a,j]:j for j in W if j!=a}
            ck(len(iv)==15)
            inv[a] = iv
        UU = tuple(i for i in U if i not in five)
        VV = tuple(i for i in V if i not in im)
        for tail in permutations(VV):
            pic = dict(zip(five+UU,im+tail))
            tr = {t:mask(pic[q] for q in bits(t))
                  for t in set.union(set(),*(set(sig(src)[pivot,j])
                                             for j in outside[1:]))}
            ss = [frozenset(tr[t] for t in sig(src)[pivot,j])
                  for j in outside[1:]]
            for a in W:
                iv = inv[a]
                if not all(S in iv for S in ss):
                    continue
                g = [None]*24
                for i in U:
                    g[i] = pic[i]
                g[pivot] = a
                for i,S in zip(outside[1:],ss):
                    g[i] = iv[S]
                if all(mask(g[j] for j in B) in octs for B in bs.values()):
                    yield bytes(g)
    for j in range(5):
        for i in range(j,24):
            pre = five[:j]+(i,)
            im = (pre+tuple(q for q in range(24) if q not in pre))[:5]
            ck(next(maps(im),None) is not None)
    stab = list(maps(five))
    ck(len(stab)==48)
    return src,stab

def mathieu():
    src,stab = golay()
    eye = bytes(range(24))
    invs = []
    for g in stab:
        if g==eye:
            continue
        f,ls = stats(g)
        ck(sum(ls)>=16)
        if max(ls)==2:
            ck(f==src)
            invs.append(g)
        else:
            ck(prod(cyc(l) for l in ls)>=1536)
    ck(len(invs)==15)
    other = [g for g in stab if g!=eye]
    # Ordered five fixed. Find either two more fixed points (one of
    # the five serves as the M23 point), or an unordered pair.
    for unordered in (False,True):
        def good(pair):
            x,y = pair
            return all(not ((g[x]==x and g[y]==y) or
                            (unordered and g[x]==y and g[y]==x))
                       for g in other)
        ck(any(good(pair) for pair in combinations(range(5,24),2)))
    for n,d,K,minm in ((22,14,256,14),(23,16,1536,20)):
        for ls in parts(n):
            if sum(i for i in ls if i!=1)<minm:
                continue
            # g^2 nonidentity in the non-involution test
            if sum(i for i in ls if i>2)<d:
                continue
            ck(prod(cyc(i) for i in ls)>=K)
    # M22:2 extremal overlay v=14: disjoint even cycles only
    for ls in parts(14,4):
        if all(i%2==0 for i in ls):
            ck(prod(cyc(i) for i in ls)>=256)
    for l in range(4,24,2):
        ck(2*cyc(l)>=3*2**(l//2))
    # Tests on M23 and M22:2: all globally active permutations
    # come from stab, since the test fixes the source five (including
    # the distinguished point, or outside the distinguished pair).
    # Choose the removed points in the fixed octad. The five are fixed
    # individually including after extension in the unordered-pair case.
    for removed in [(0,),tuple(i for i in range(5,24) if src>>i&1)[:2]]:
        pts = [j for j in range(24) if j not in removed]
        def restrict(g):
            return bytes(pts.index(g[i]) for i in pts)
        small = [restrict(g) for g in stab
                 if {g[i] for i in removed}==set(removed)]
        sanity(small,restrict(invs[0]))

def main():
    analytic()
    basic(rows[0],psym(),1451520)
    basic(rows[1],line(),16320)
    basic(rows[2],plane(),120960)
    mathieu()
    print("closed: (28,6) (17,8) (17,7) (21,7) (22,2) (22,1) (23,5)")

if __name__ == "__main__":
    main()
