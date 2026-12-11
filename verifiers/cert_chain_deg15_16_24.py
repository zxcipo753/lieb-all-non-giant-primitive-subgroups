from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations
from bisect import bisect_left
from math import factorial, isqrt

def need(condition, msg):
    if not condition:
        raise ArithmeticError(msg)

# ln units. ln of a normalized mantissa is tabulated at 1+i/N.
N = 32768
U = 1 << 40
low, high = [0], [0]
for j in range(N, 2*N):
    low.append(low[-1] + U//(j+1))
    high.append(high[-1] + (U+j-1)//j)
l2, h2 = low[-1], high[-1]

def logs(x):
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
    i, rem = divmod((a-b)*N, b)
    return (low[i] + k*(l2 if k >= 0 else h2),
            high[i+bool(rem)] + k*(h2 if k >= 0 else l2))

def ceil(x):
    return -((-x.numerator)//x.denominator)

def eu(x):
    # upper exp(x/U)
    a = ceil(x)
    k = a//l2
    def base(i):
        return i*(l2 if i >= 0 else h2)
    while base(k)+l2 < a:
        k += 1
    i = bisect_left(low, a-base(k))
    return F(N+i, N) * F(2)**k

def pu(x, a, b):
    if not x:
        return F(0)
    return eu(F(logs(x)[1]*a, b))

def motion(p, m):
    y = pu(p, 2, m)-1
    return min(F(1), pu(max(y, 0), m, 2))

def check_planes():
    # binary order, 14 affine planes
    planes = []
    for v in range(1,8):
        for b in range(2):
            planes.append(tuple(i for i in range(8)
                                if (bin(i & v).count('1') % 2) == b))
    # B / sum x = numerator / (16^3 * sum integers)
    # Q = product(16+i)/16^8. Grid allowance includes (17/16)^theta.
    # Cache integer powers not needed in the inner plane sum.
    for x in combinations_with_replacement(range(17), 8):
        S = sum(x)
        if not S:
            continue
        A = sum(x[i]*x[j]*x[k]*x[l] for i,j,k,l in planes)
        Q = 1
        for i in x:
            Q *= 16+i
        need((1000*A)**10 * (17 * 16**8)**7 <=
             (38*S*16**3)**10 * (16*Q)**7, "plane constant")

def cycle_ratio(v):
    if v == 1:
        return F(1)
    # On a cycle rotate the tiling. Total degree <= v suffices.
    best = {3:F(6), 4:F(12)}.get(v, F(1))
    for b in range(v//3+1):
        if (v-3*b) % 2:
            continue
        c = (v-3*b)//2
        for i in range(b+1):
            for j in range(b-i+1):
                l = b-i-j
                if c+2*i+3*j+4*l <= v:
                    best = max(best, 2**c*4**i*F(21,4)**j*6**l)
    return best

CYC = [None]+[cycle_ratio(i) for i in range(1,25)]

def cycles(g):
    seen = set()
    sizes = []
    for x in range(len(g)):
        if x not in seen:
            y, k = x, 0
            while y not in seen:
                seen.add(y)
                k += 1
                y = g[y]
            sizes.append(k)
    return sizes

# Paths: squared ratio against product of edge moduli squared.
PATH = [1,1]
for v in range(2,17):
    PATH.append(max(PATH[v-k]*q for k,q in ((2,4),(3,16),(4,24))
                    if v >= k))

def overlay(g,h):
    mask = 0
    ans = F(1)
    for i in range(16):
        if mask >> i & 1:
            continue
        todo = [i]
        size = ends = 0
        while todo:
            x = todo.pop()
            if mask >> x & 1:
                continue
            mask |= 1 << x
            size += 1
            ends += int(g[x] == x) + int(h[x] == x)
            todo.extend((g[x],h[x]))
        if size == 2:
            ans *= 4
        elif size >= 3:
            ans *= PATH[size] if ends else CYC[size]**2
    return ans

def affine_data():
    I = []
    linear = []
    for a,b,c,d in permutations(range(1,16),4):
        g = (0,a,b,a^b,c,a^c,b^c,a^b^c)
        if len(set(g)) != 8 or d in g:
            continue
        g += tuple(x^d for x in g)
        linear.append(g)
        sizes = cycles(g)
        if max(sizes) > 2:
            rat = F(1)
            for l in sizes:
                rat *= CYC[l]
            need(rat >= 576, ("linear cycles",sizes,rat))
        elif sizes.count(2) == 6:
            for b0 in set(i^g[i] for i in range(16)):
                I.append(tuple(x^b0 for x in g))
    need(len(linear) == 20160 and len(set(I)) == len(I) == 840,
         "affine enumeration")
    Ks = (128,192,256,320,384,448,512,576)
    r = [overlay(I[0],h) for h in I]
    nb = [i for i in range(1,len(I)) if r[i] < Ks[-1]**2]
    mat = {(i,j):overlay(I[i],I[j]) for i in nb for j in nb if i<j}
    levels = []
    for K in Ks:
        colors = []
        for i in nb:
            if r[i] >= K*K:
                continue
            for col in colors:
                if all(mat[j,i] >= K*K for j in col):
                    col.append(i)
                    break
            else:
                colors.append([i])
        levels.append((K,1+len(colors)))
    return linear,levels

def radial(n):
    return (F(sum(logs(j)[0] for j in range(n,2*n)), n)
            -U*sum((F(1,j) for j in range(1,n)),F(0))-2*h2)

def ff(d, const):
    x = (1+1/F(d))*logs(1+d)[0]+const
    return x.numerator//x.denominator

# All sup tables bound the continuum by monotonicity in d within each cell.
# L = i/2, t = j/4. Store twice the supremum in log units, rounded up.
def tables(n,chain,z):
    k = len(chain)
    alpha = [F(j-1,n-1) for j in chain]
    const = radial(n)
    slopes = range(49)
    ts = range(7) if n == 16 else range(1)
    fix = [None]*len(slopes)
    mov = [[None]*len(ts) for i in slopes]
    W = 160
    for b in range(W, n*W):
        f = ff(F(b,W), const)
        d = F(b+1,W)
        x = d-1+z
        hf = sum(logs(a*x+(1-a)*z)[1] for a in alpha)
        # moved part (2) in dimension 16
        vals = []
        for j in ts:
            if n == 24:
                vals.append(2*hf)
            else:
                p = min(F(1), max(F(0), F(20,j)-4*x)) if j else F(1)
                vals.append(ceil(10*logs((4*x+p)/5)[1]-F(j,2)*U*p))
        for i in slopes:
            y = 2*hf-i*f
            if fix[i] is None or fix[i]<y:
                fix[i] = y
            row = mov[i]
            for j in ts:
                y = vals[j]-i*f
                if row[j] is None or row[j]<y:
                    row[j] = y
    return (n,k,z,fix,mov)

def budget(table,lp,m):
    n,k,z,fx,mv = table
    # bound 2*n*log H, log units
    fm = n-m
    bias = -2*k*fm*logs(z)[0]
    # 2*t*2log_2(P) in log units for t=j/4.
    tau = (lp*U+l2-1)//l2
    best = min(i*lp + fm*fx[i] +
               min(j*tau + m*y for j,y in enumerate(row))
               for i,row in enumerate(mv))
    return eu(F(best+bias,2*n))

def trace_edges(n,p,lp,C):
    b = F(1)
    old = F(1)
    for j in range(1,n):
        new = min(F(1),p/factorial(j+1))
        b += new/old
        old = new
    f1, fb = ff(1,C), ff(b,C)
    need(fb>f1,"chord")
    return min(F(n,2)*(b-1), (b-1)*F(lp-n*f1,2*(fb-f1)))

def small_large(n,k,order):
    h = 8 if n==24 else 4
    need(order*F(1,16)**(h-1) < h**h, "small end")
    need(n*ff(5,radial(n)) >= k*logs(5)[1] and
         n*(5*U-logs(6)[1]) >= 5*k*U, "large end")

def mathieu(lo,p,table):
    H = budget(table,logs(p)[1],0)
    u = motion(p,16)
    b = max(min(u,p/1024),min(motion(p,18),p/512))
    pay = H*pu(b,5,12)
    # Every term except the identity and possibly one involution is paid.
    return 1+u+pay <= lo or 1+H*pu(u,5,12) <= lo or H <= lo

def affine(lo,p,tabs,levels):
    lp = logs(p)[1]
    u = {m:motion(p,m) for m in (8,12,14,15,16)}
    plane = min(210*u[8], F(38,1000)*pu(p,7,10)*
                trace_edges(16,p,lp,radial(16)))
    for tab in tabs:
        H = {m:budget(tab,lp,m) for m in u}
        b = {m:min(u[m],p/(256 if m==16 else 576))
             for m in (12,14,15,16)}
        pay = max(H[m]*pu(v,3,8) for m,v in b.items())
        # Given a cap v, surplus is bounded by
        # v*(1-pay/(H_m*v^a))_+; a zero v needs no payment.
        def frac(m,v):
            if not v:
                return F(0)
            return max(F(0),1-pay/(H[m]*pu(v,3,8)))
        cost = 1+pay+plane*frac(8,u[8])
        prev = 0
        cap = u[12]
        # Prefix bounds on the sorted exceptional weights.
        for K,E in levels:
            E = max(E,prev)
            cost += (E-prev)*cap*frac(12,cap)
            prev = E
            cap = min(cap,p/K)
        if cost <= lo:
            return True
    return False

def scan(n,k,order,test):
    small_large(n,k,order)
    # dyadic outward intervals with relative width about 1/256.
    lo = F(17,16)
    while lo < 5**k:
        p = lo + F(max(1,(lo*256).__floor__()),65536)
        need(test(lo,p), ("interval",n,lo,p))
        lo = p

# Exact complex PSD sanity cases, including singular blocks, negative-real
# triangle contributions, non-real holonomies, and diagonal phase changes.
# AGL is summed directly on four equal diagonal blocks; zero terms skipped.
def sanity(linear):
    zero,one = (F(0),F(0)),(F(1),F(0))
    def mul(x,y):
        return (x[0]*y[0]-x[1]*y[1], x[1]*y[0]+x[0]*y[1])
    def conj(x):
        return (x[0],-x[1])
    def add(x,y):
        return (x[0]+y[0],x[1]+y[1])
    def norm(x):
        return x[0]**2+x[1]**2
    def dot(x,y):
        return add(mul(conj(x[0]),y[0]),mul(conj(x[1]),y[1]))
    def sqrt_up(x):
        D = 1 << 60
        q = isqrt((x.numerator*D*D)//x.denominator)
        return F(q+int(q*q*x.denominator < x.numerator*D*D),D)
    for ph in [(F(-1),F(0)),(F(-3,5),F(4,5)),(F(0),F(-1))]:
        V = [(one,zero), ((F(3,5),0),(F(4,5),0)),
             ((F(3,5),0),mul((F(4,5),0),ph)), (zero,one)]
        V = [tuple(mul(q,t) for t in v) for q,v in
             zip((one,ph,(F(0),F(1)),conj(ph)),V)]
        A = [[dot(x,y) for y in V] for x in V]
        P = zero
        for perm in permutations(range(4)):
            x = one
            for i in range(4):
                x = mul(x,A[i][perm[i]])
            P = add(P,x)
        need(P[1]==0 and P[0]>=1,"PSD permanent")
        sq = [[norm(x) for x in row] for row in A]
        total = F(0)
        for g in linear:
            # To stay in the four blocks, b must have high bits zero.
            if any((x^y)>>2 for x,y in enumerate(g)):
                continue
            for b in range(4):
                prod = F(1)
                for i in range(16):
                    prod *= sq[i%4][(g[i]^b)%4]
                total += sqrt_up(prod)
        need(total <= P[0]**4,"direct complex affine sum")

def main():
    check_planes()
    linear,levels = affine_data()
    sanity(linear)
    mt = tables(24,(24,23,22,21,20,16,3),F(1))
    scan(24,7,244823040,lambda x,y: mathieu(x,y,mt))
    at = [tables(16,(16,15,14,12,8),z) for z in (F(1,2),F(1))]
    scan(16,5,322560,lambda x,y: affine(x,y,at,levels))
    print("(24, 1) M(24)")
    print("(16, 11) AGL(4,2)")
    print("(16, 16) 2^4:S6")
    print("(15, 4) A8 = PSL(4,2)")

if __name__ == "__main__":
    main()
