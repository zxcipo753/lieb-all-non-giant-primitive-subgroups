from fractions import Fraction as F
from math import factorial
from random import Random

def need(ok):
    if not ok:
        raise ArithmeticError("certificate failed")

Z, I = F(0), F(1)
Q = F(7, 3)
N = 31
D = 1 << 25

def ir(n, k):
    if not n:
        return 0
    a = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        b = ((k-1)*a + n // a**(k-1)) // k
        if b >= a:
            return a
        a = b

def rootlo(x, k):
    return F(ir((x.numerator * D**k) // x.denominator, k), D)

def rootup(x, k):
    return rootlo(x, k) + F(1, D)

def gridlo(x):
    return F((x.numerator * D) // x.denominator, D)

def gridup(x):
    return -gridlo(-x)

# Taylor polynomial with directed rounding. On [0,2] the tail
# after term 15 is at most (2**16 / 16!) / (1 - 2/17).
def el(x):
    x = gridlo(x)
    need(0 <= x <= 2)
    a = I
    for j in range(15, 0, -1):
        a = I + gridlo(a*x/j)
    return a

def eu(x):
    x = gridup(x)
    need(0 <= x <= 2)
    a = I
    for j in range(15, 0, -1):
        a = I + gridup(a*x/j)
    return a + gridup(F(2**16, factorial(16)) * F(17, 15))

def wl(x):
    return rootlo(x**7, 3)

def wu(x):
    return rootup(x**7, 3)

# Upper bound on a parameter known to be in [0,1]. cut(a)
# entails that the parameter is < a.
def cutoff(cut):
    l, r = 0, D
    while r-l > 1:
        m = (r+l)//2
        if cut(F(m, D)):
            r = m
        else:
            l = m
    return F(r, D)

def frame():
    prod = I
    for r in range(1, 32):
        c = I - rootup(F(1, r+1), r)
        need(c > F(1, 10))
        prod *= c**r
    need(prod > F(141, 1000)**496)
    x = F(11, 25)
    need(x**4 < (Q*F(141, 1000)*(1+x/20))**3)

def hull_bound(U, g):
    h = []
    for i in range(len(U)):
        while len(h) >= 2:
            a, b = h[-2:]
            if (U[b]/U[a])**(i-b) > (U[i]/U[b])**(b-a):
                break
            h.pop()
        h.append(i)
    total = Z
    for a, b in zip(h, h[1:]):
        d = b-a
        rhs = (U[b]/U[a])**7
        # Bound the root even if outward rounding put a slope
        # slightly beyond log h(1).
        l, r = 0, 2*D
        need((2*el(2*g))**(3*d) > rhs)
        while r-l > 1:
            m = (l+r)//2
            y = F(m, D)
            if (y*el(g*y))**(3*d) > rhs:
                r = m
            else:
                l = m
        total += F(d*r, D)
    return total

def interval(l, r, tighten):
    g = 2*l-l*l
    be = g/Q
    L = rootup((eu(1-l*l)/(l*l))**3, 14)
    s0 = 1/r-r
    M = cutoff(lambda x: (1+x)*el(be*wl(x)) > L**2)
    if M <= F(11, 25):
        return True
    M2 = cutoff(lambda x: 4*x*el(2*be*wl(x)) > L**3)
    def H(x):
        return x*eu(be*wu(x))
    h1, h2 = H(M), H(M2)
    tail = 1/M-1
    U = [I]
    for k in range(1, N+1):
        v = min(h1**k, L**(k+1)/(factorial(k+1)+tail**k))
        if k >= 2:
            v = min(v, h2**k)
        U.append(v)
    if hull_bound(U, g) < s0:
        return True
    if tighten and g*(Q-1)*wu(M) <= 1:
        delta = 1-1/el(2*be)
        for k in range(3, N+1):
            def cut(x):
                b = (k*x-1)/(k-1)
                return (1+2*x+2*x*b+max(Z,b)**2 >
                        L**3*(1-delta*wl(x)))
            U[k] = min(U[k], H(cutoff(cut))**k)
        return hull_bound(U, g) < s0
    return False

def cover(l, r, depth):
    if interval(l, r, depth >= 9):
        return
    need(depth < 20)
    m = (l+r)/2
    cover(l, m, depth+1)
    cover(m, r, depth+1)

# Gaussian rational complex arithmetic
zero, one = (Z,Z), (I,Z)

def plus(a,b):
    return (a[0]+b[0], a[1]+b[1])

def times(a,b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

def bar(a):
    return (a[0], -a[1])

def sm(c,a):
    return (c*a[0], c*a[1])

def xij(a):
    return a[0]**2+a[1]**2

def perm(A):
    n = len(A)
    v = [zero]*(1 << n)
    v[0] = one
    for mask in range((1 << n)-1):
        i = bin(mask).count("1")
        for j in range(n):
            bit = 1 << j
            if not mask & bit:
                k = mask | bit
                v[k] = plus(v[k], times(v[mask], A[i][j]))
    return v[-1]

def trial(A):
    n = len(A)
    prod = I
    for i in range(n):
        need(A[i][i] == one)
        row = Z
        for j in range(n):
            a = A[i][j]
            need(a == bar(A[j][i]))
            x = xij(a)
            need(x <= 1)
            # Exact upper bound on x^(7/3); keep zeros exact.
            row += min(x*x, wu(x))
        prod *= row
    p, im = perm(A)
    need(im == 0 and p >= 1)
    # Upper bound on cap at z=1, for the regression cases.
    score = prod**3 / p**14
    need(score <= 1)
    return score

def regressions():
    rng = Random(29871)
    phase = [one, (F(3,5), F(4,5)), (F(5,13), -F(12,13))]
    B = [[one if i == j else
          sm(F(-1,2), times(bar(phase[i]), phase[j]))
          for j in range(3)] for i in range(3)]
    need(perm(B) == (F(3,2), Z))
    trial(B)
    trial([[B[i%3][j%3] if i//3 == j//3 else zero
            for j in range(6)] for i in range(6)])
    # Rational unit vectors on the real 3-sphere in complex dimension 2
    def spin(t,s,w):
        d = t*t+s*s+w*w
        return (((1-d)/(1+d), 2*t/(1+d)),
                (2*s/(1+d), 2*w/(1+d)))
    def gram(V):
        return [[plus(times(bar(a[0]),b[0]), times(bar(a[1]),b[1]))
                 for b in V] for a in V]
    def mix(A, u):
        return [[a if i == j else sm(u,a) for j,a in enumerate(row)]
                for i,row in enumerate(A)]
    for n in (3,4,5,7):
        args = [[F(rng.randint(-8,8),7) for _ in range(3)]
                for i in range(n)]
        def mat(coords):
            return gram([spin(*z) for z in coords])
        best = trial(mat(args))
        # Adversarial coordinate mutations: retain larger tested ratio.
        for step in range(36):
            v = [a[:] for a in args]
            v[rng.randrange(n)][rng.randrange(3)] += F(rng.choice((-1,1)),
                                                        2+step//4)
            A = mat(v)
            score = trial(A)
            if score >= best:
                args, best = v, score
        A = mat(args)
        for u in (F(1,256), F(1,2), F(63,64)):
            trial(mix(A,u))

if __name__ == "__main__":
    frame()
    cover(F(1,32), I, 0)
    regressions()
    print("OK: p=14/3, n<=32")
