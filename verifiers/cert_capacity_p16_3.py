from fractions import Fraction as F
from math import factorial, isqrt

PWR = F(16, 3)
GRID = 1 << 32
fac = [factorial(i) for i in range(33)]

def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)

def up_power(x):
    # Upper bound for x^(8/3), 0 <= x <= 1.
    if x == 0 or x == 1:
        return F(x)
    a = x.numerator**8 * GRID**3
    b = x.denominator**8
    target = (a + b - 1) // b
    lo, hi = 0, GRID
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 >= target:
            hi = mid
        else:
            lo = mid
    return F(hi, GRID)

def up_sqrt(x):
    a = x.numerator * GRID**2
    b = x.denominator
    v = (a + b - 1) // b
    k = isqrt(v)
    return F(k + int(k*k < v), GRID)

def small_log(x):
    # 1 <= x <= 2
    y = (x - 1) / (x + 1)
    yy = y*y
    w = y
    low = F(0)
    for j in range(10):
        low += 2*w / (2*j + 1)
        w *= yy
    return low, low + 2*w / (21*(1-yy))

LOG2 = small_log(F(2))

def logs(x):
    require(x >= 1, "log argument")
    k = 0
    while x > 2:
        k += 1
        x /= 2
    a, b = small_log(x)
    return a + k*LOG2[0], b + k*LOG2[1]

def row_bound(R, c):
    require(0 < c <= 1, "entry cap")
    prev = F(1)
    total = F(0)
    for k in range(1, 32):
        d = min(c**k, R**(k+1) / fac[k+1])
        total += up_power(d/prev)
        prev = d
    return total

def cost(t, s):
    return t*t + 2*t*s - 1 + 2*logs(1/t)[1]

def proof_certificate():
    require(F(41,400)**5 <= F(1,40)**3, "small L power")
    require(62*F(41,20)/40 <= PWR*F(20,21), "small L slope")
    require(cost(F(1,31), F(31)) <= PWR*logs(F(5))[0], "large L")

    # Exceptional removal of a high-overlap pair
    t = F(1,2)
    s = row_bound(F(38,25), F(1))
    rebate = (2*t-t*t)*F(9,10)**3
    require(cost(t,s) - rebate <= PWR*logs(F(19,10))[0]/2,
            "exceptional pair")

    count = 0
    for h in range(1050, 5000):
        ell, R = F(h,1000), F(h+1,1000)
        c = min(F(1), R*R-1)
        if 1360 <= h < 1520:
            c = min(c, F(9,10))
        s = row_bound(R,c)
        t = 2 / (s + up_sqrt(s*s+4))
        require(0 < t <= 1, "extension weight")
        require(cost(t,s) <= PWR*logs(ell)[0], "interval " + str(h))
        count += 1

    n, d = 32, 5
    linear = 1
    for j in range(d):
        linear *= n - 2**j
    require(F(n,d+1) == PWR and n*linear == 319979520, "affine base")
    require(linear == 9999360, "linear stabilizer")
    print("intervals:", count)
    print("absolute dominance: AGL(5,2) degree 32; PSL(5,2) degree 31")

if __name__ == "__main__":
    proof_certificate()


from math import comb, prod
from random import Random

def flats(d,k):
    # Number of affine k-flats in binary dimension d
    return (2**(d-k) * prod(2**d-2**i for i in range(k))) // \
           prod(2**k-2**i for i in range(k))

def fixed_dimensions():
    c = {}
    for k in range(5,-1,-1):
        v = flats(5,k) * prod(32-2**i for i in range(k,5))
        c[k] = v - sum(c[d]*flats(d,k) for d in c)
    c[-1] = 319979520 - sum(c.values())
    require(min(c.values()) >= 0 and c[5] == 1, "fixed affine flats")
    return c

def equi_tests():
    n = 32
    counts = fixed_dimensions()
    for rho in (F(-1,31), F(0), F(1,10), F(1,2), F(1)):
        perm = sum(comb(n,k)*fac[k]*rho**k*(1-rho)**(n-k)
                   for k in range(n+1))
        actual = sum(v * abs(rho)**(n-(2**d if d >= 0 else 0))
                     for d,v in counts.items())
        w = up_power(rho*rho)
        wl = max(F(0), w-F(1,GRID)) if w not in (0,1) else w
        require(actual <= (1+31*wl)**6, "equi group/base")
        require((1+31*w)**6 <= perm, "equi PSD")
    require(32 <= 2**6 <= 2**16, "aligned pairs")
    require(32**6 <= F(fac[32],2**31), "polygon")

# Integer pairs for exact Gaussian integers.
def add(a,b):
    return a[0]+b[0], a[1]+b[1]

def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]

def cj(a):
    return a[0], -a[1]

def put(dic, key, val):
    dic[key] = add(dic.get(key,(0,0)),val)

def gram(rows, diag):
    mat = []
    for i,u in enumerate(rows):
        rr = []
        for j,v in enumerate(rows):
            b = (diag[i] if i == j else 0, 0)
            for a,c in zip(u,v):
                b = add(b, mul(a,cj(c)))
            rr.append(b)
        mat.append(rr)
    return mat

def gram_perm_rank2(rows, diag):
    # E prod_i (diag[i] + |row_i . Z|^2), independent complex Gaussians
    poly = {(0,0,0):(1,0)}
    for u,d in zip(rows,diag):
        terms = [(1,a,b,mul(u[a],cj(u[b]))) for a in range(2)
                 for b in range(2)]
        if d:
            terms.append((0,0,0,(d,0)))
        nxt = {}
        for (k,h,j),v in poly.items():
            for dk,dh,dj,w in terms:
                put(nxt,(k+dk,h+dh,j+dj),mul(v,w))
        poly = nxt
    ans = (0,0)
    for (k,h,j),v in poly.items():
        if h == j:
            ans = add(ans,mul(v,(fac[h]*fac[k-h],0)))
    require(ans[1] == 0 and ans[0] > 0, "rank2 moment")
    return ans[0]

def gram_perm_small(mat):
    dp = {0:(1,0)}
    for row in mat:
        nd = {}
        for mask,v in dp.items():
            for j,w in enumerate(row):
                bit = 1 << j
                if not (mask & bit):
                    put(nd,mask | bit,mul(v,w))
        dp = nd
    a,b = dp[(1 << len(mat))-1]
    require(b == 0 and a > 0, "small Gram permanent")
    return a

def numerical_comparison(rows, diag):
    mat = gram(rows,diag)
    n = len(rows)
    dd = [mat[i][i][0] for i in range(n)]
    raw = (gram_perm_rank2(rows,diag) if len(rows[0]) == 2
           else gram_perm_small(mat))
    perm = F(raw,prod(dd))
    w = [[up_power(F(a*a+b*b, dd[i]*dd[j]))
          for j,(a,b) in enumerate(row)] for i,row in enumerate(mat)]
    u = [F(1)]*n
    for it in range(60):
        v = [sum(a*b for a,b in zip(row,u)) for row in w]
        upper = prod(v)/prod(u)
        if upper**3 <= perm**16:
            return
        # Only choosing a trial scaling. Rounding the scaling cannot
        # invalidate an upper bound evaluated at that scaling.
        u = [F(max(1,round(GRID*(a+1/b)/2)),GRID) for a,b in zip(u,v)]
    raise ArithmeticError("sample not resolved by the trial scaling")

def regression():
    equi_tests()
    rng = Random(27041)
    for complex_case in (False, True):
        def draw():
            return (rng.randrange(-5,6),
                    rng.randrange(-5,6) if complex_case else 0)
        rows = []
        while len(rows) < 32:
            u = [draw(), draw()]
            if any(a or b for a,b in u):
                rows.append(u)
        norms = [sum(a*a+b*b for a,b in u) for u in rows]
        numerical_comparison(rows,[0]*32)
        numerical_comparison(rows,[rng.randint(1,v) for v in norms])
        numerical_comparison(rows,[32*v for v in norms])  # near I
        other = [[draw() for j in range(10)] for i in range(10)]
        numerical_comparison(other,[1]*10)
    print("PSD regression tests passed")

if __name__ == "__main__":
    regression()
