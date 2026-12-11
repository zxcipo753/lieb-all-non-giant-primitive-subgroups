#!/usr/bin/env python3
"""Exact certificates for the two natural Mathieu actions. Python standard library only."""
import ast
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, isqrt, prod
from pathlib import Path

def need(ok, why):
    if not ok:
        raise ArithmeticError(str(why))

TYPES = {
    11: {(2,)*4:165, (4,4):990, (3,)*3:440, (2,8):1980, (5,5):1584,
         (2,3,6):1320, (11,):1440},
    12: {(2,)*4:495, (2,)*6:396, (2,2,4,4):2970, (2,3,6):15840,
         (2,8):11880, (2,10):9504, (3,)*3:1760, (3,)*4:2640,
         (4,4):2970, (4,8):11880, (5,5):9504, (6,6):7920, (11,):17280}
}
GENS = {
    11: [[10,8,11,4,7,6,5,2,9,1,3], [4,11,3,7,5,1,6,8,2,9,10]],
    12: [[2,3,1,5,6,4,8,9,7,10,11,12], [1,4,7,3,6,9,2,5,8,10,11,12],
         [1,9,5,6,2,7,8,4,3,10,11,12], [10,2,3,7,6,5,4,9,8,1,11,12],
         [1,2,3,8,9,7,6,4,5,11,10,12], [1,2,3,7,8,9,4,5,6,10,12,11]]
}

@lru_cache(None)
def fock(n):
    if n<=1: return (F(1),)
    if n==2: return (F(1),F(1))
    if n==3: return (F(1),F(2,3))
    if n==4: return (F(1),F(1,3),F(1,3))
    out=[F(1)]+[F(0)]*(n//2)
    delta=[F(0)]*len(out)
    for k in range(n-2):
        small=fock(k)
        for r in range(1,len(out)):
            gain=F(0)
            if r-1<len(small):
                gain=small[r-1]*F(r*comb(k,2*r-2),comb(n,2)*comb(n-2,2*r-2))
            delta[r]=gain+(1-F(2,n-k-1))*delta[r]
            out[r]+=delta[r]
    if n==6:
        # Mix in the average over the 15 perfect matchings on six vertices.
        alt=(1,F(1,5),F(1,15),F(1,15))
        out=[(31*x+y)/32 for x,y in zip(out,alt)]
    return tuple(out)

SCALE=1<<28
def floorq(x):
    return x.numerator//x.denominator
def ceilq(x):
    return -floorq(-x)
def down(x):
    return F(floorq(x*SCALE),SCALE)
def up(x):
    return -down(-x)

@lru_cache(maxsize=180000)
def power(x,a,b=1):
    """Upper dyadic enclosure of x^(a/b)."""
    x=F(x)
    need(x>=0 and a>=0 and b>=1,'power domain')
    if a==0:return F(1)
    if x==0:return F(0)
    e=F(a,b); a,b=e.numerator,e.denominator
    v=x**a
    if b==1:return up(v)
    z=ceilq(v*SCALE**b)
    if b==2:
        h=isqrt(z)
        return F(h+(h*h<z),SCALE)
    lo,hi=0,1<<((z.bit_length()+b-1)//b)
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**b>=z:hi=mid
        else:lo=mid
    return F(hi,SCALE)

def logunit(x):
    u=(x-1)/(x+1); v=u; acc=F(0)
    for j in range(12):
        acc+=2*v/(2*j+1); v*=u*u
    return down(acc),up(acc+2*v/(25*(1-u*u)))
L2,H2=logunit(F(2))
@lru_cache(maxsize=120000)
def logs(x):
    x=F(x); need(x>0,'log domain')
    k=x.numerator.bit_length()-x.denominator.bit_length()
    y=x/F(2)**k
    if y<1:k-=1;y*=2
    need(1<=y<2,'log reduction')
    l,h=logunit(y)
    return l+min(k*L2,k*H2),h+max(k*L2,k*H2)

@lru_cache(None)
def radial_constants(n,c):
    v=F(sum(logs(j)[0] for j in range(c*n,(c+1)*n)),n)-logs(c)[1]
    v-=sum(F(1,j) for j in range(c,c*n))+(c+1)*logs(1+F(1,c))[1]
    a=1/(2*F(c+1)*(c*n+1)*(1+F(4*(n-1),3*(c+1)*(c*n+2))))
    return v,a
@lru_cache(maxsize=120000)
def rad(n,c,d):
    d=F(d);v,a=radial_constants(n,c)
    return down((1+c/d)*logs(1+d/c)[0]+v+a*(d-1))

def inverse_upper(test,maximum,den=2048):
    """Upper endpoint for an unknown bounded by maximum and by a monotone test."""
    a,b=0,ceilq(F(maximum)*den)
    while b-a>1:
        mid=(a+b)//2
        if test(F(mid,den)):b=mid
        else:a=mid
    return min(F(maximum),F(b,den))

def row_cap(n,p):
    previous=F(1); bound=F(1)
    for j in range(1,n):
        prefix=min(F(1),p/factorial(j+1))
        bound+=prefix/previous
        previous=prefix
    return bound

def fock_lower(n,e,p,b):
    # Lower bounds on the actual matching sums for an edge mass at least e.
    s=[F(1),e,max(F(0),(e*e*(1+F(1,comb(n,2)))-2*(b-1)*e)/2)]
    for r in range(3,n//2+1):
        s.append(s[-1]*max(F(0),e-2*(r-1)*(b-1))/r)
    delta=F(0); total=F(1)
    for k in range(n-1):
        N=n-k
        gain=sum(a*s[r]*F(r*comb(k,2*r-2),comb(n,2)*comb(n-2,2*r-2))
                 for r,a in enumerate(fock(k),1) if r<len(s))
        if k==0:
            delta=gain
        else:
            u=1-F(2,N-1); v=F(2*N,(N-1)*k)/p
            point=max(delta,-u/(2*v))
            delta=max(F(0),down(gain+u*point+v*point*point))
        total+=delta
    return total

@lru_cache(maxsize=12000)
def geometry(n,p):
    lp=logs(p)[1]; b=row_cap(n,p)
    E=min(F(n*(n-1),2),3*(p-1))
    masses={r:b-1 for r in range(1,n+1)}
    for c in (1,2,4):
        t,a=radial_constants(n,c)
        # Lower chord slope. The additive constant cancels.
        slope=((1+c/b)*logs(1+b/c)[0]-(1+c)*logs(1+F(1,c))[1])/(b-1)+a
        need(slope>0,'radial chord')
        E=min(E,(lp-n*rad(n,c,1))/(2*slope))
        for r in set([n,8,9,10,11,12,6]) & set(masses):
            masses[r]=inverse_upper(lambda s:r*rad(n,c,1+s)+(n-r)*rad(n,c,1)>=lp,masses[r])
    E=inverse_upper(lambda e:fock_lower(n,e,p,b)>p,up(E),512)
    E=up(E)
    masses={j:min(v,up(2*E/j)) for j,v in masses.items()}
    return E,b,masses

@lru_cache(maxsize=30000)
def unit_cycle(l,q):
    """Cycle permanent lower bound; q is the geometric mean of squared arc moduli."""
    if l==2:return 1+q
    if l==3:return max(1+2*q,6*q)
    if l==4:
        return max(12*q*q,1+4*q/(1+2*q))
    pair=1+q
    tri=1+2*q-q*q+max(F(0),3*q-1)**2
    return max(tri**j*pair**((l-3*j)//2) for j in range(l//3+1))

def short_product(others,p):
    if not others:return F(1)
    if p<=1:return F(0)
    # Here the complement of the longest cycles has only these forms.
    if len(set(others))==1:
        l=others[0]; d=len(others)
        # For repeated 4-cycles use the log-convex monomial/linear lower bounds.
        def lower(q):
            if l==4 and d>1:return max(1+2*q,12*q*q)
            return unit_cycle(l,q)
        q=inverse_upper(lambda u:lower(u)**d>=p,1,4096)
        return power(q,l*d,2)
    need(others==(2,3),'mixed short cycles')
    return min(F(1),p/12,power(max(F(0),power(p,2,5)-1),5,2))

def main_cycle_lower(typ,q):
    l=max(typ); count=typ.count(l)
    if l==4 and count>1:
        # Both lower bounds multiply after geometric averaging over cycles.
        return max((1+F(11,5)*q)**count,(12*q*q)**count)
    return unit_cycle(l,q)**count

def matching_budget(n,p,E,r):
    h=n//2
    m=F(comb(h,r))*(E/h)**r
    if r==2:
        w=F(h-1,2*h); c2=fock(n)[2]
        cut=inverse_upper(lambda e:e/3+c2*w*e*e>=p-1,E)
        m=min(m,w*cut*cut,(E*E*(1-F(4,n))+E)/2)
    c=fock(n)
    if r<len(c) and c[r]>0:m=min(m,(p-1)/c[r])
    return up(m)

def ordinary_cap(typ,p):
    m=sum(typ)
    return min(F(1),power(max(F(0),power(p,2,m)-1),m,2))

# The actions are probabilities or monomial budgets. Each has total cost at most one.
ZS=(F(1,8),F(1,4),F(3,8),F(1,2),F(3,4),F(1))
def action_names(n):
    return ([('base',z) for z in ZS]+[('walk',r,f) for f in range(n-9)
            for r in ('open','closed')]+[('pair',t) for t in TYPES[n]]
            +[('triple',(2,)*6)]*(n==12)+[('list',t) for t in TYPES[n]])

@lru_cache(maxsize=30000)
def row_profile(n,p,j,parts):
    E,b,original=geometry(n,p)
    if parts==1:return E,b,original,None
    lower1=rad(n,1,1)
    K=logs(p)[1]-n*lower1
    a=radial_constants(n,1)[1]
    def psi_lo(x):
        return (1+1/(1+F(x)))*logs(2+x)[0]-2*H2+a*x
    def psi_hi(x):
        return (1+1/(1+F(x)))*logs(2+x)[1]-2*L2+a*x
    vlo=K*j/parts; vhi=K*(j+1)/parts
    blo=min(K-vlo,(n-8)*vhi/8)
    def inv(x):
        return inverse_upper(lambda u:psi_lo(u)>=x,b-1,2048)
    st=inv(vhi/8); sb=inv(blo/(n-8))
    D=dict(original)
    for r in [8,9,10,11,12,6,4,2,3,5]:
        if r<=n:
            upper=vhi if r<=8 else min(K,r*vhi/8)
            D[r]=min(D[r],inv(upper/r))
    # The eighth largest row mass lies in [0,st]. Bound sum of row masses
    # by two inverse-function chords for each possible location of that row.
    best=F(0); cap=b-1
    for u in range(12):
        low,high=st*u/12,st*(u+1)/12
        sl=psi_lo(cap)-psi_hi(low)
        top=8*cap if sl<=0 else min(8*cap,8*low+max(F(0),vhi-8*psi_lo(low))*(cap-low)/sl)
        tail=(n-8)*high
        if psi_lo(high)>0:tail=min(tail,blo*high/psi_lo(high))
        best=max(best,(top+tail)/2)
    return min(E,up(best)),b,D,(st,sb)

def anchor_cap(t,p):
    K=prod(factorial(5)**(l//5)*factorial(l%5) for l in t)
    return inverse_upper(lambda x:x>F(1,2) and K*x*x*(2*x-1)**2>=p,1)

def lower_base(n,p,z,m,b,E,D,profile):
    k=n-7;h=n-m
    factors=[F(i-1,n-1) for i in range(8,n+1)]
    x=(h*z+min(F(m),2*logs(p)[1]/L2))/n
    J=(1-x)*sum((1-al)/(al*(b-1+z)+1-al) for al in factors)
    H=prod(al*(D+z)+1-al for al in factors)/(1+J)
    if profile is not None:
        a1,a2=profile
        left=prod(al*(a1+z)+1-al for al in factors)
        right=prod(al*(a2+z)+1-al for al in factors)
        H=min(H,power(left**8*right**(n-8),1,n)/(1+J))
    H=min(H,prod(al*(2*E/n+z)+(1-al)*x for al in factors))
    h0=prod(al*D+z for al in factors)
    if profile is not None:
        lh=prod(al*a1+z for al in factors)
        rh=prod(al*a2+z for al in factors)
        h0=min(h0,power(lh**8*rh**(n-8),1,n))
    ident=z**k/h0
    need(0<=ident<1,'identity charge')
    return down(1/(H*power(1/z,k*h,n)*(1-ident)))

# Exact coefficient ledger. A unit in a row is 1/16777216 of one unit of charge per B_g.
QDEN=1<<24
def units(x):
    return min(10**16,max(0,floorq(x*QDEN)))

def ledger(n,p,bins,exception,jrow=0,parts=1):
    ts=list(TYPES[n]); k=n-7; E,b,D,profile=row_profile(n,p,jrow,parts)
    s2=matching_budget(n,p,E,2); s3=matching_budget(n,p,E,3)
    s4=matching_budget(n,p,E,4)
    names=action_names(n); rows=[]
    for t in ts:
        m=sum(t); h=n-m; l=max(t); M=t.count(l)*l
        others=tuple(j for j in t if j<l)
        cap=min(ordinary_cap(t,p),anchor_cap(t,p))
        if exception and t==(2,)*4:
            cap=min(cap,p/48)
        base=[lower_base(n,p,z,m,b,E,D[n],profile) for z in ZS]
        qmax=inverse_upper(lambda q:main_cycle_lower(t,q)>=p,1)
        for j in range(bins):
            q0,q1=qmax*j/bins,qmax*(j+1)/bins
            block=main_cycle_lower(t,q0)
            if block>p:continue
            B=min(cap,power(q1,M,2)*short_product(others,p/block))
            if not B:continue
            B=up(B)
            row=[units(v/power(B,n-2*k,n)) for v in base]
            for _,mode,f in names[len(base):len(base)+2*(n-9)]:
                r=k-f-(mode=='closed')
                fits=(l==k-f if mode=='closed' else l>k-f)
                if f<=h and fits and q0:
                    S=D[M]
                    need(S>0,'row mean')
                    if S<=q0:
                        row.append(10**16)
                    else:
                        pr=F(comb(h,f)*M,comb(n,f)*(n-f))
                        row.append(units(pr*q0**r/(S*(S-q0)**(r-1)*B)))
                else:row.append(0)
            cost=F(TYPES[n][t],3*comb(n,4))*s2
            if t==(2,)*4:
                # These involutions index distinct four-edge matchings.
                # Cauchy–Schwarz bounds the same sum of square roots.
                cost=min(cost,power(TYPES[n][t]*s4,1,2))
            pair=units(1/(cost*power(B,m-4,m)))
            row.extend(pair if t1==t else 0 for t1 in ts)
            if n==12:
                row.append(units(20/(s3*power(B,1,2))) if t==(2,)*6 else 0)
            # A fixed type and an ordered path through r+1 distinct points.
            r=min(k-1,l-1)
            paths=prod(range(n-r,n))
            cost=F(TYPES[n][t],paths)
            # The edge-weighted start is used throughout this column.
            if q0 and (r==1 or D[M]>q0):
                lst=units(q0**r/(cost*(2*E/n)*(D[M]-q0)**(r-1)*B))
            elif q0 and r>1:
                lst=10**16
            else:lst=0
            row.extend(lst if t1==t else 0 for t1 in ts)
            need(len(row)==len(names),'action dimensions')
            rows.append(row)
    return names,rows

def groups(n):
    ident=bytes(range(n)); k=n-7
    generators=[bytes(v-1 for v in g) for g in GENS[n]]
    need(all(sorted(g)==list(range(n)) for g in generators),'generators')
    tables=[bytes.maketrans(ident,g) for g in generators]
    group=[ident]; seen={ident}
    for g in group:
        for table in tables:
            h=g.translate(table)
            if h not in seen:
                seen.add(h);group.append(h)
    need(len(group)==prod(range(8,n+1))==len({g[:k] for g in group}),'sharp bases')
    hist=Counter(); involutions=[]; triples=Counter()
    for g in group[1:]:
        mask=0; sizes=[]
        for i in range(n):
            if mask & (1<<i):continue
            v=i; length=0
            while not mask & (1<<v):
                mask|=1<<v; v=g[v]; length+=1
            if length>1:sizes.append(length)
        typ=tuple(sorted(sizes));hist[typ]+=1
        if typ==(2,)*4:involutions.append(g)
        if typ==(2,)*6:
            pairs=[(i,g[i]) for i in range(n) if i<g[i]]
            triples.update(combinations(pairs,3))
    need(hist==TYPES[n],'cycle census')
    four_matchings={tuple((i,g[i]) for i in range(n) if i<g[i]) for g in involutions}
    need(len(four_matchings)==len(involutions) and all(len(m)==4 for m in four_matchings),'four-edge incidence')
    if n==12:need(max(triples.values())==1 and len(triples)==7920,'triple incidence')
    rep=involutions[0]; conjugates={rep}; todo=[rep]
    for g in todo:
        for t in generators:
            y=bytearray(n)
            for i in range(n):y[t[i]]=t[g[i]]
            y=bytes(y)
            if y not in conjugates:
                conjugates.add(y);todo.append(y)
    need(conjugates==set(involutions),'involution conjugacy')
    for other in involutions:
        if other==rep:continue
        used=set(); K=F(1)
        for i in range(n):
            if i in used:continue
            component={i}; stack=[i]
            while stack:
                u=stack.pop()
                for v in (rep[u],other[u]):
                    if v not in component:component.add(v);stack.append(v)
            used.update(component)
            v=len(component)
            if v<=1:continue
            path=any(rep[j]==j or other[j]==j for j in component)
            bound=max(4**j*2**((v-3*j)//2) for j in range(v//3+1))
            if v==4:bound=max(bound,F(49,10) if path else 12)
            K*=bound
        need(K>=48,'involution overlay')
    return group

def cmul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c
def cadd(z,w):return z[0]+w[0],z[1]+w[1]

def complex_sanity(n,group):
    zero=(0,0); one=(1,0); imag=(0,1)
    public=((one,one,zero),(one,zero,one),(zero,one,imag))
    for private in (1,2,3):
        gram=[]
        for i in range(n):
            row=[]
            for j in range(n):
                z=(private**2 if i==j else 0,0)
                for (a,b),w in zip(public[i%3],public[j%3]):
                    z=cadd(z,cmul((a,-b),w))
                row.append(z)
            gram.append(row)
        phase=cmul(cmul(gram[0][1],gram[1][2]),gram[2][0])
        need(phase[1]!=0,'nonreal triangle')
        dp=[zero]*(1<<n);dp[0]=one
        for mask in range(1,1<<n):
            i=bin(mask).count('1')-1
            dp[mask]=(0,0); bits=mask
            while bits:
                bit=bits&-bits; bits-=bit
                dp[mask]=cadd(dp[mask],cmul(gram[i][bit.bit_length()-1],dp[mask^bit]))
        P,im=dp[-1];need(im==0,'real Gram permanent')
        mag=[[isqrt(a*a+b*b) for a,b in row] for row in gram]
        need(all(mag[i][j]**2==sum(z*z for z in gram[i][j]) for i in range(n) for j in range(n)),'exact moduli')
        need(sum(prod(mag[i][j] for i,j in enumerate(g)) for g in group)<=P,'group sum on Gram')
        norm=private**2+2
        @lru_cache(None)
        def match(mask):
            if not mask:return (1,)+(0,)*(n//2)
            first=mask&-mask;rest=mask^first
            a=list(match(rest));bits=rest
            while bits:
                b=bits&-bits;bits-=b
                x=mag[first.bit_length()-1][b.bit_length()-1]**2
                smaller=match(rest^b)
                for r in range(1,len(a)):a[r]+=x*smaller[r-1]
            return tuple(a)
        S=match((1<<n)-1)
        need(sum(c*F(s,norm**(2*r)) for r,(c,s) in enumerate(zip(fock(n),S)))<=F(P,norm**n),'matching bound on Gram')

def poly_interval(coeffs,l,h):
    # Bernstein coefficients on [l,h] obtained by expanding in powers of (x-l)/(h-l).
    d=len(coeffs)-1
    mon=[sum(coeffs[i]*comb(i,j)*l**(i-j)*(h-l)**j for i in range(j,d+1)) for j in range(d+1)]
    return min(sum(mon[j]*F(comb(i,j),comb(d,j)) for j in range(i+1)) for i in range(d+1))

def elementary_checks():
    for l,h,abc in [(F(0),F(1,3),(1,2,-1)),(F(1,3),F(1),(2,-4,8))]:
        c=[F(0)]*5
        for i,a in enumerate(abc):
            for j,b in enumerate(abc):c[i+j]+=a*b
        for i in range(4):c[i]-=comb(3,i)
        for j in range(24):
            need(poly_interval(c,l+(h-l)*j/24,l+(h-l)*(j+1)/24)>=0,'path motion cap')
    v=F(13,16)
    need(4/v>=F(49,10) and 2/v-4+8*v>=F(49,10) and 8*v*v>=2,'four-point path')
    q=F(9,22)
    need(4/(1+2*q)==F(11,5) and 12*q*q>=1+F(11,5)*q and 24*q>=F(11,5),'four-cycle linear cap')
    need(fock(11)[1:5]==(F(1,3),F(1433,35640),F(34,10395),F(73,415800)),'degree eleven coefficients')
    need(fock(12)[1:6]==(F(1,3),F(937,23760),F(6103,1995840),F(31,184800),F(1,1995840)),'degree twelve coefficients')

def rays(n):
    k=n-7
    h=n//2
    other_count=sum(TYPES[n].values())-TYPES[n][(2,)*4]
    coefficient=F(other_count,256)+comb(h,4)*F(3,h)**4
    need(coefficient<16**3,'identity neighbourhood with four-edge matching budget')
    threshold=prod(1+F(s-1,n-1)*5 for s in range(8,n+1))
    need(n*rad(n,1,6)>=logs(threshold)[1],'radial crossing')
    need(n*(1-logs(7)[1]/6)>k,'radial derivative')
    return threshold

def verify_band(n,records):
    cells=0; prev=None
    for left,right,subrows in records:
        left,right=F(left),F(right)
        need((prev is None or prev==left) and left<right,'P cover');prev=right
        covered=F(0)
        for j,parts,bins,exc,weights in subrows:
            need(covered==F(j,parts) and exc in (0,1) and bins>=1,'row-profile cover')
            covered+=F(1,parts)
            names,rows=ledger(n,right,bins,exc,j,parts)
            need(len(set(i for i,y in weights))==len(weights) and all(0<=i<len(names) and y>=0 for i,y in weights),'nonnegative prices')
            need(all(sum(row[i]*y for i,y in weights)>=QDEN*1000000 for row in rows),'insufficient price')
            price=F(sum(y for i,y in weights),1000000)+(ordinary_cap((2,)*4,right) if exc else 0)
            need(price<=left-1,'P price')
            cells+=1
        need(covered==1,'row-profile endpoint')
    return (F(records[0][0]),prev,cells)
# Embedded rational price certificates. Each sparse price vector is in millionths.
BANDS = [
    [
        ('17/16', '51/40', [
            (0, 1, 24, 0, [(0, 161), (10, 149), (18, 247), (19, 47)]),
        ]),
        ('51/40', '153/100', [
            (0, 1, 24, 0, [(0, 1101), (10, 1711), (18, 3238), (19, 403)]),
        ]),
        ('153/100', '459/250', [
            (0, 1, 24, 0, [(0, 6925), (10, 8400), (12, 2411), (18, 18499)]),
        ]),
        ('459/250', '1377/625', [
            (0, 1, 24, 0, [(0, 32035), (10, 28306), (12, 9390), (18, 72822)]),
        ]),
        ('1377/625', '12891/5000', [
            (0, 1, 24, 0, [(0, 103345), (10, 67459), (12, 24772), (18, 194541)]),
        ]),
        ('12891/5000', '15391/5000', [
            (0, 1, 24, 0, [(1, 292820), (10, 144412), (18, 330017), (19, 49252)]),
        ]),
        ('15391/5000', '17891/5000', [
            (0, 1, 24, 0, [(1, 475287), (10, 270262), (18, 485313), (19, 71299)]),
        ]),
        ('17891/5000', '2627/625', [
            (0, 1, 24, 0, [(1, 751994), (10, 420729), (18, 697361), (19, 80329)]),
        ]),
        ('2627/625', '12383/2500', [
            (0, 1, 24, 0, [(1, 1163331), (10, 635717), (18, 952776), (19, 86163)]),
        ]),
        ('12383/2500', '29141/5000', [
            (0, 2, 24, 0, [(0, 303491), (6, 36522), (7, 97359), (10, 389097), (19, 61578)]),
            (2, 4, 24, 0, [(1, 1746496), (7, 524551), (10, 829204), (19, 66720)]),
            (6, 8, 48, 0, [(1, 1746496), (10, 931316), (18, 887209), (19, 82000)]),
            (7, 8, 48, 0, [(2, 2021958), (10, 846226), (18, 1027053), (19, 25984)]),
        ]),
        ('29141/5000', '63907/10000', [
            (0, 1, 24, 0, [(2, 2495283), (10, 1032044), (18, 1274462), (19, 8335)]),
        ]),
        ('63907/10000', '17383/2500', [
            (0, 2, 24, 0, [(0, 297646), (6, 101854), (7, 127226), (10, 565711), (19, 96862)]),
            (2, 4, 24, 0, [(1, 2459615), (6, 685), (7, 646738), (10, 1178703), (19, 81715), (20, 98613)]),
            (6, 8, 48, 0, [(2, 2939690), (10, 1239093), (18, 946535), (19, 261)]),
            (14, 16, 48, 0, [(2, 2939690), (10, 1239093), (18, 1194641), (19, 261)]),
            (15, 16, 48, 0, [(1, 2349466), (10, 1364080), (18, 1567323), (19, 81869)]),
        ]),
        ('17383/2500', '37383/5000', [
            (0, 2, 24, 0, [(0, 333117), (6, 108874), (7, 137797), (10, 648401), (19, 106902)]),
            (2, 4, 24, 0, [(1, 2854003), (7, 699564), (10, 1349031), (19, 83965), (20, 128096)]),
            (6, 8, 48, 0, [(1, 415018), (2, 2931467), (10, 1459058), (18, 1046953)]),
            (28, 32, 48, 0, [(1, 2908713), (10, 1583878), (18, 1348079), (19, 81382)]),
            (29, 32, 48, 0, [(1, 2681380), (10, 1583878), (18, 1510077), (19, 81382)]),
            (30, 32, 48, 0, [(1, 2399939), (10, 1583878), (18, 1684604), (19, 81382)]),
            (31, 32, 48, 0, [(1, 2062264), (10, 1583878), (18, 1756631), (19, 81382)]),
        ]),
        ('37383/5000', '77383/10000', [
            (0, 2, 24, 0, [(0, 244284), (1, 126353), (6, 112564), (7, 138048), (10, 681453), (19, 106935)]),
            (2, 4, 24, 0, [(1, 2946672), (6, 20398), (7, 734366), (10, 1446165), (19, 97375), (20, 168451)]),
            (6, 8, 48, 0, [(1, 619944), (2, 2903359), (10, 1573134), (18, 1097921)]),
            (28, 32, 48, 0, [(1, 3073418), (10, 1698045), (18, 1403204), (19, 81458)]),
            (29, 32, 48, 0, [(1, 550306), (2, 2676296), (10, 1573134), (18, 1386376)]),
            (15, 16, 48, 0, [(1, 2789564), (10, 1698045), (18, 1853987), (19, 81458)]),
        ]),
        ('77383/10000', '8', [
            (0, 2, 24, 0, [(0, 3615), (1, 431632), (6, 115939), (7, 131873), (10, 701699), (19, 99151)]),
            (2, 4, 24, 0, [(1, 2902917), (6, 76415), (7, 779856), (10, 1560106), (19, 128657), (20, 251883)]),
            (6, 8, 48, 0, [(1, 857888), (2, 2825562), (10, 1691710), (18, 1150192)]),
            (28, 32, 48, 0, [(1, 826310), (2, 2778506), (10, 1691710), (18, 1295664)]),
            (29, 32, 48, 0, [(1, 760609), (2, 2601740), (10, 1691710), (18, 1451778)]),
            (30, 32, 48, 0, [(1, 680044), (2, 2386127), (10, 1691710), (18, 1619909)]),
            (31, 32, 48, 0, [(1, 2286966), (10, 1814954), (18, 1950810), (19, 80257)]),
        ]),
        ('8', '33/4', [
            (0, 2, 24, 0, [(1, 454373), (6, 119902), (7, 136505), (10, 741725), (19, 103332)]),
            (2, 4, 24, 0, [(1, 2788860), (6, 149937), (7, 831611), (10, 1679759), (19, 170761), (20, 363565)]),
            (6, 8, 48, 1, [(1, 1064939), (2, 2779668), (10, 1503773), (18, 1198099)]),
            (28, 32, 80, 1, [(1, 3364664), (10, 1623788), (18, 1471881), (19, 86586)]),
            (29, 32, 80, 1, [(1, 676666), (2, 2825151), (10, 1497319), (18, 1456756)]),
            (30, 32, 80, 1, [(1, 604895), (2, 2590603), (10, 1497319), (18, 1626209)]),
            (31, 32, 80, 1, [(1, 2369213), (10, 1623788), (18, 1991398), (19, 86586)]),
        ]),
        ('33/4', '17/2', [
            (0, 2, 24, 0, [(1, 474089), (6, 122853), (7, 140745), (10, 782659), (19, 107485)]),
            (2, 4, 24, 0, [(1, 2644832), (6, 229862), (7, 884879), (10, 1804399), (19, 217219), (20, 487784)]),
            (6, 8, 48, 1, [(1, 1265381), (2, 2737911), (10, 1561044), (18, 1246849)]),
            (28, 32, 80, 1, [(1, 913794), (2, 2991610), (10, 1547975), (18, 1349678)]),
            (29, 32, 80, 1, [(1, 840842), (2, 2800330), (10, 1554259), (18, 1516827)]),
            (30, 32, 80, 1, [(1, 750540), (2, 2564377), (10, 1554259), (18, 1692574)]),
            (31, 32, 80, 1, [(1, 2477627), (10, 1679891), (18, 2084446), (19, 86609)]),
        ]),
        ('17/2', '35/4', [
            (0, 2, 24, 0, [(1, 492756), (6, 126390), (7, 145166), (10, 824342), (19, 111984)]),
            (2, 4, 24, 0, [(1, 3637769), (7, 828968), (10, 1792146), (19, 92970), (20, 206231)]),
            (6, 8, 48, 1, [(1, 1461974), (2, 2705138), (10, 1618049), (18, 1294115)]),
            (28, 32, 80, 1, [(1, 1086624), (2, 2975001), (10, 1594604), (18, 1396529)]),
            (29, 32, 80, 1, [(1, 998868), (2, 2782156), (10, 1610900), (18, 1574039)]),
            (30, 32, 80, 1, [(1, 891335), (2, 2547196), (10, 1610900), (18, 1757982)]),
            (31, 32, 80, 1, [(1, 762002), (2, 2266248), (10, 1610900), (18, 1939294)]),
        ]),
        ('35/4', '9', [
            (0, 2, 24, 0, [(1, 512255), (6, 129730), (7, 149632), (10, 866379), (19, 116475)]),
            (2, 4, 24, 0, [(1, 3786327), (7, 855398), (10, 1883696), (19, 96154), (20, 225741)]),
            (6, 8, 48, 1, [(1, 1648530), (2, 2683124), (10, 1674676), (18, 1341811)]),
            (28, 32, 80, 1, [(1, 1257660), (2, 2960821), (10, 1640861), (18, 1442998)]),
            (29, 32, 80, 1, [(1, 1155534), (2, 2767689), (10, 1667339), (18, 1632039)]),
            (30, 32, 80, 1, [(1, 1030297), (2, 2532030), (10, 1667339), (18, 1822082)]),
            (31, 32, 80, 1, [(1, 880206), (2, 2251493), (10, 1667339), (18, 2026180)]),
        ]),
        ('9', '37/4', [
            (0, 2, 24, 0, [(1, 531271), (6, 133414), (7, 154290), (10, 909003), (19, 120706)]),
            (2, 4, 24, 0, [(1, 3944842), (7, 880140), (10, 1975740), (19, 97201), (20, 241621)]),
            (6, 8, 48, 1, [(1, 1880341), (2, 2614927), (10, 1733315), (18, 1393217)]),
            (28, 32, 80, 1, [(1, 1466018), (2, 2902674), (10, 1688833), (18, 1493340)]),
            (29, 32, 80, 1, [(1, 1347060), (2, 2713463), (10, 1725694), (18, 1694696)]),
            (30, 32, 80, 1, [(1, 1200807), (2, 2481924), (10, 1725694), (18, 1892647)]),
            (31, 32, 80, 1, [(1, 1025185), (2, 2205697), (10, 1725694), (18, 2105226)]),
        ]),
        ('37/4', '19/2', [
            (0, 2, 24, 0, [(1, 522558), (6, 151350), (7, 161088), (10, 957759), (19, 130271)]),
            (2, 4, 24, 0, [(1, 4098980), (7, 904971), (10, 2069328), (19, 98984), (20, 241799)]),
            (6, 8, 48, 1, [(1, 2106321), (2, 2552729), (10, 1791722), (18, 1441665)]),
            (28, 32, 80, 1, [(1, 1672571), (2, 2852932), (10, 1736424), (18, 1541405)]),
            (29, 32, 80, 1, [(1, 1536199), (2, 2665817), (10, 1783853), (18, 1753666)]),
            (30, 32, 80, 1, [(1, 1368280), (2, 2436584), (10, 1783852), (18, 1959059)]),
            (31, 32, 80, 1, [(1, 1165623), (2, 2161379), (10, 1783852), (18, 2178352)]),
        ]),
        ('19/2', '39/4', [
            (0, 2, 24, 0, [(1, 539445), (6, 155611), (7, 165453), (10, 1002083), (19, 135539)]),
            (2, 4, 24, 0, [(1, 4257838), (7, 930774), (10, 2163794), (19, 102132), (20, 241258)]),
            (12, 16, 48, 1, [(1, 4571657), (10, 1742403), (18, 1179435), (19, 62487)]),
            (13, 16, 48, 1, [(1, 2273672), (2, 2559687), (10, 1779570), (18, 1458102)]),
            (28, 32, 80, 1, [(1, 1821424), (2, 2864766), (10, 1781272), (18, 1585979)]),
            (29, 32, 80, 1, [(1, 1674048), (2, 2678570), (10, 1839325), (18, 1811250)]),
            (30, 32, 80, 1, [(1, 1489930), (2, 2446485), (10, 1839325), (18, 2022791)]),
            (31, 32, 80, 1, [(1, 1268444), (2, 2169021), (10, 1839325), (18, 2249896)]),
        ]),
        ('39/4', '10', [
            (0, 2, 24, 0, [(1, 528946), (6, 174432), (7, 172825), (10, 1052156), (19, 145703)]),
            (2, 4, 24, 0, [(1, 4411383), (7, 956455), (10, 2259883), (19, 104711), (20, 241227)]),
            (12, 16, 48, 1, [(1, 4747412), (10, 1784374), (18, 1210834), (19, 61548)]),
            (13, 16, 48, 1, [(1, 2486460), (2, 2514956), (10, 1826873), (18, 1503048)]),
            (28, 32, 80, 1, [(1, 2016264), (2, 2830697), (10, 1828008), (18, 1635324)]),
            (29, 32, 80, 1, [(1, 1849986), (2, 2642550), (10, 1888606), (18, 1866428)]),
            (30, 32, 80, 1, [(1, 1647272), (2, 2414525), (10, 1896926), (18, 2090140)]),
            (31, 32, 80, 1, [(1, 1401533), (2, 2139584), (10, 1896926), (18, 2325570)]),
        ]),
        ('10', '41/4', [
            (0, 2, 24, 0, [(1, 546382), (6, 178511), (7, 177277), (10, 1097263), (19, 150592)]),
            (2, 4, 24, 0, [(1, 4570466), (7, 980369), (10, 2356181), (19, 106385), (20, 237261)]),
            (12, 16, 48, 1, [(1, 4921655), (10, 1826274), (18, 1241025), (19, 60767)]),
            (13, 16, 48, 1, [(1, 2692907), (2, 2475892), (10, 1873765), (18, 1545968)]),
            (28, 32, 80, 1, [(1, 2168578), (2, 2837094), (10, 1873607), (18, 1680289)]),
            (29, 32, 80, 1, [(1, 1989974), (2, 2648784), (10, 1935601), (18, 1918445)]),
            (30, 32, 80, 1, [(1, 1770279), (2, 2418314), (10, 1953467), (18, 2154661)]),
            (31, 32, 80, 1, [(1, 1505599), (2, 2142112), (10, 1953467), (18, 2396701)]),
        ]),
        ('41/4', '21/2', [
            (0, 2, 24, 0, [(1, 564272), (6, 182474), (7, 181836), (10, 1142688), (19, 155520)]),
            (2, 4, 24, 0, [(1, 4568300), (6, 43654), (7, 1021043), (10, 2473882), (19, 133233), (20, 292642)]),
            (12, 16, 48, 1, [(1, 2895274), (2, 2445063), (10, 1778284), (18, 1179460)]),
            (26, 32, 80, 1, [(1, 2444230), (2, 2877722), (10, 1777047), (18, 1295872)]),
            (27, 32, 80, 1, [(1, 2444230), (2, 2877722), (10, 1859005), (18, 1505889)]),
            (28, 32, 80, 1, [(1, 2347142), (2, 2821890), (10, 1919463), (18, 1728141)]),
            (29, 32, 80, 1, [(1, 2154077), (2, 2634842), (10, 1982871), (18, 1973866)]),
            (30, 32, 80, 1, [(1, 1913849), (2, 2402704), (10, 2010426), (18, 2220583)]),
            (31, 32, 80, 1, [(1, 1625174), (2, 2125588), (10, 2010426), (18, 2470978)]),
        ]),
        ('21/2', '43/4', [
            (0, 2, 24, 0, [(1, 583511), (6, 185435), (7, 185954), (10, 1188423), (19, 160226)]),
            (2, 4, 24, 0, [(1, 4544399), (6, 92880), (7, 1064090), (10, 2595665), (19, 164099), (20, 357845)]),
            (12, 16, 48, 1, [(1, 3073910), (2, 2441342), (10, 1820761), (18, 1210248)]),
            (26, 32, 80, 1, [(1, 2623943), (2, 2872414), (10, 1819399), (18, 1329635)]),
            (27, 32, 80, 1, [(1, 2623943), (2, 2872414), (10, 1903073), (18, 1545828)]),
            (56, 64, 80, 1, [(1, 2389640), (2, 2678006), (10, 1904088), (18, 1643014)]),
            (57, 64, 80, 1, [(1, 2296459), (2, 2593657), (10, 1932246), (18, 1757664)]),
            (29, 32, 80, 1, [(1, 2308748), (2, 2626043), (10, 2029725), (18, 2025300)]),
            (30, 32, 80, 1, [(1, 2051848), (2, 2395403), (10, 2067075), (18, 2286140)]),
            (31, 32, 80, 1, [(1, 1741707), (2, 2118355), (10, 2067075), (18, 2543315)]),
        ]),
        ('43/4', '11', [
            (0, 2, 24, 0, [(1, 602151), (6, 189291), (7, 190582), (10, 1234468), (19, 165263)]),
            (2, 4, 24, 0, [(1, 4505093), (6, 147579), (7, 1107659), (10, 2720234), (19, 197271), (20, 425866)]),
            (12, 16, 48, 1, [(1, 3097600), (2, 2584884), (10, 1860133), (18, 1237400)]),
            (26, 32, 80, 1, [(1, 2794166), (2, 2875223), (10, 1861322), (18, 1363569)]),
            (27, 32, 80, 1, [(1, 2794166), (2, 2875223), (10, 1946731), (18, 1584908)]),
            (56, 64, 80, 1, [(1, 2543739), (2, 2679688), (10, 1947644), (18, 1684927)]),
            (57, 64, 80, 1, [(1, 2446053), (2, 2596717), (10, 1976610), (18, 1803004)]),
            (29, 32, 80, 1, [(1, 2457046), (2, 2627157), (10, 2076129), (18, 2077018)]),
            (30, 32, 80, 1, [(1, 2183516), (2, 2396164), (10, 2123395), (18, 2349451)]),
            (31, 32, 80, 1, [(1, 1852437), (2, 2118032), (10, 2123395), (18, 2614737)]),
        ]),
        ('11', '45/4', [
            (0, 2, 24, 0, [(1, 621653), (6, 191919), (7, 194482), (10, 1281099), (19, 169454)]),
            (2, 4, 24, 0, [(1, 4446592), (6, 207158), (7, 1153805), (10, 2848496), (19, 232325), (20, 502402)]),
            (12, 16, 48, 1, [(1, 3329294), (2, 2524291), (10, 1904418), (18, 1270259)]),
            (26, 32, 80, 1, [(1, 2930755), (2, 2905174), (10, 1903645), (18, 1398631)]),
            (27, 32, 80, 1, [(1, 2930755), (2, 2905174), (10, 1990818), (18, 1625295)]),
            (56, 64, 80, 1, [(1, 2665529), (2, 2705157), (10, 1991655), (18, 1727099)]),
            (57, 64, 80, 1, [(1, 2563349), (2, 2621561), (10, 2021412), (18, 1848663)]),
            (29, 32, 80, 1, [(1, 2577170), (2, 2654459), (10, 2123007), (18, 2130479)]),
            (30, 32, 80, 1, [(1, 2287022), (2, 2418000), (10, 2179616), (18, 2414383)]),
            (31, 32, 80, 1, [(1, 1937729), (2, 2134943), (10, 2179616), (18, 2686523)]),
        ]),
        ('45/4', '23/2', [
            (0, 2, 24, 0, [(1, 640689), (6, 195369), (7, 198881), (10, 1327980), (19, 174557)]),
            (2, 4, 24, 0, [(1, 4378887), (6, 268804), (7, 1199740), (10, 2978716), (19, 270425), (20, 580425)]),
            (12, 16, 48, 1, [(1, 3485119), (2, 2543789), (10, 1945743), (18, 1300620)]),
            (26, 32, 80, 1, [(1, 3058805), (2, 2950755), (10, 1944348), (18, 1430348)]),
            (27, 32, 80, 1, [(1, 3058805), (2, 2950755), (10, 2033171), (18, 1663057)]),
            (56, 64, 80, 1, [(1, 2783496), (2, 2748915), (10, 2033914), (18, 1767659)]),
            (57, 64, 80, 1, [(1, 2674091), (2, 2661466), (10, 2064430), (18, 1891388)]),
            (29, 32, 80, 1, [(1, 2689309), (2, 2695674), (10, 2168040), (18, 2180687)]),
            (30, 32, 80, 1, [(1, 2384676), (2, 2453774), (10, 2225667), (18, 2470791)]),
            (31, 32, 80, 1, [(1, 2020875), (2, 2166928), (10, 2225667), (18, 2750393)]),
        ]),
        ('23/2', '47/4', [
            (0, 2, 24, 0, [(1, 659743), (6, 198935), (7, 203367), (10, 1375196), (19, 179138)]),
            (2, 4, 24, 0, [(1, 4296076), (6, 335627), (7, 1247793), (10, 3112042), (19, 309631), (20, 663947)]),
            (12, 16, 48, 1, [(1, 3700392), (2, 2501022), (10, 1989284), (18, 1332837)]),
            (26, 32, 80, 1, [(1, 3260670), (2, 2920317), (10, 1987472), (18, 1466565)]),
            (27, 32, 80, 1, [(1, 3260670), (2, 2920317), (10, 2078107), (18, 1704868)]),
            (56, 64, 80, 1, [(1, 2967290), (2, 2720607), (10, 2078762), (18, 1812545)]),
            (57, 64, 80, 1, [(1, 2849226), (2, 2632802), (10, 2110121), (18, 1938737)]),
            (58, 64, 80, 1, [(1, 2720258), (2, 2537471), (10, 2148866), (18, 2076341)]),
            (59, 64, 80, 1, [(1, 2575210), (2, 2430222), (10, 2188359), (18, 2219986)]),
            (30, 32, 80, 1, [(1, 2539630), (2, 2426324), (10, 2274580), (18, 2533255)]),
            (31, 32, 80, 1, [(1, 2149433), (2, 2140341), (10, 2274580), (18, 2819510)]),
        ]),
        ('47/4', '12', [
            (0, 2, 24, 0, [(1, 679169), (6, 201925), (7, 207516), (10, 1422880), (19, 184303)]),
            (2, 4, 24, 0, [(1, 4116301), (6, 429355), (7, 1304167), (10, 3258862), (19, 366094), (20, 779493)]),
            (12, 16, 48, 1, [(1, 3851993), (2, 2532384), (10, 2029997), (18, 1362650)]),
            (26, 32, 80, 1, [(1, 3400882), (2, 2962062), (10, 2027851), (18, 1499136)]),
            (54, 64, 80, 1, [(1, 3292546), (2, 2902156), (10, 2045515), (18, 1605541)]),
            (55, 64, 80, 1, [(1, 3198343), (2, 2833878), (10, 2071301), (18, 1720821)]),
            (56, 64, 80, 1, [(1, 3091627), (2, 2756783), (10, 2120736), (18, 1853052)]),
            (57, 64, 80, 1, [(1, 2970358), (2, 2669203), (10, 2152923), (18, 1982694)]),
            (58, 64, 80, 1, [(1, 2834366), (2, 2571211), (10, 2192215), (18, 2122499)]),
            (59, 64, 80, 1, [(1, 2683085), (2, 2462438), (10, 2232620), (18, 2269963)]),
            (30, 32, 80, 1, [(1, 2646882), (2, 2459138), (10, 2320358), (18, 2589826)]),
            (31, 32, 80, 1, [(1, 2239030), (2, 2168336), (10, 2320357), (18, 2883697)]),
        ]),
        ('12', '99/8', [
            (0, 2, 24, 0, [(1, 707935), (6, 207041), (7, 214095), (10, 1494967), (19, 191728)]),
            (2, 4, 24, 0, [(1, 3779181), (6, 587810), (7, 1395963), (10, 3488951), (19, 459516), (20, 975363)]),
            (12, 16, 48, 1, [(1, 4125785), (2, 2523745), (10, 2092938), (18, 1408207)]),
            (26, 32, 80, 1, [(1, 3658615), (2, 2968022), (10, 2090301), (18, 1549484)]),
            (54, 64, 80, 1, [(1, 3542945), (2, 2908687), (10, 2108645), (18, 1659691)]),
            (55, 64, 80, 1, [(1, 3442229), (2, 2840695), (10, 2134862), (18, 1778853)]),
            (56, 64, 80, 1, [(1, 3324327), (2, 2761031), (10, 2185715), (18, 1914393)]),
            (57, 64, 80, 1, [(1, 3192515), (2, 2672226), (10, 2219112), (18, 2048625)]),
            (58, 64, 80, 1, [(1, 3048065), (2, 2575485), (10, 2259304), (18, 2194437)]),
            (59, 64, 80, 1, [(1, 2883307), (2, 2464960), (10, 2301162), (18, 2347139)]),
            (30, 32, 80, 1, [(1, 2844241), (2, 2461581), (10, 2391252), (18, 2677892)]),
            (31, 32, 80, 1, [(1, 2402893), (2, 2167979), (10, 2391252), (18, 2980351)]),
        ]),
        ('99/8', '51/4', [
            (0, 2, 24, 0, [(1, 736925), (6, 211798), (7, 220470), (10, 1567919), (19, 199244)]),
            (2, 4, 24, 0, [(1, 3209905), (6, 809998), (7, 1507998), (10, 3751150), (19, 589592), (20, 1249706)]),
            (12, 16, 48, 1, [(1, 4384937), (2, 2537252), (10, 2155056), (18, 1454073)]),
            (26, 32, 80, 1, [(1, 3811292), (2, 3081945), (10, 2150335), (18, 1597303)]),
            (54, 64, 80, 1, [(1, 3687329), (2, 3017605), (10, 2169235), (18, 1711211)]),
            (55, 64, 80, 1, [(1, 3581583), (2, 2946385), (10, 2195958), (18, 1834239)]),
            (56, 64, 80, 1, [(1, 3461401), (2, 2865656), (10, 2248131), (18, 1975484)]),
            (57, 64, 80, 1, [(1, 3324482), (2, 2773709), (10, 2282795), (18, 2114383)]),
            (58, 64, 80, 1, [(1, 3170618), (2, 2670568), (10, 2323791), (18, 2263521)]),
            (59, 64, 80, 1, [(1, 2999127), (2, 2555854), (10, 2367020), (18, 2421373)]),
            (30, 32, 80, 1, [(1, 2956473), (2, 2550893), (10, 2459409), (18, 2762909)]),
            (31, 32, 80, 1, [(1, 2497132), (2, 2246297), (10, 2459409), (18, 3077071)]),
        ]),
        ('51/4', '105/8', [
            (0, 2, 24, 0, [(1, 766339), (6, 216035), (7, 226507), (10, 1641682), (19, 206805)]),
            (2, 4, 24, 0, [(1, 3328996), (6, 843380), (7, 1555573), (10, 3927599), (19, 614496), (20, 1314009)]),
            (12, 16, 48, 1, [(1, 4628672), (2, 2560702), (10, 2216504), (18, 1498118)]),
            (26, 32, 80, 1, [(1, 3883657), (2, 3267114), (10, 2208500), (18, 1642848)]),
            (54, 64, 80, 1, [(1, 3759441), (2, 3200609), (10, 2228067), (18, 1760322)]),
            (55, 64, 80, 1, [(1, 3652262), (2, 3125517), (10, 2255172), (18, 1886968)]),
            (56, 64, 80, 1, [(1, 3528201), (2, 3038590), (10, 2308675), (18, 2031163)]),
            (57, 64, 80, 1, [(1, 3387217), (2, 2939958), (10, 2344517), (18, 2174371)]),
            (58, 64, 80, 1, [(1, 3228617), (2, 2829209), (10, 2386336), (18, 2327853)]),
            (59, 64, 80, 1, [(1, 3053719), (2, 2707445), (10, 2430915), (18, 2490545)]),
            (60, 64, 80, 1, [(1, 2862061), (2, 2574442), (10, 2467795), (18, 2656897)]),
            (61, 64, 80, 1, [(1, 2648689), (2, 2426605), (10, 2506540), (18, 2832295)]),
            (31, 32, 80, 1, [(1, 2540736), (2, 2378095), (10, 2525542), (18, 3165818)]),
        ]),
        ('105/8', '27/2', [
            (0, 2, 24, 0, [(1, 795613), (6, 220547), (7, 232704), (10, 1716105), (19, 213891)]),
            (2, 4, 24, 0, [(1, 3466683), (6, 873217), (7, 1601320), (10, 4104174), (19, 635482), (20, 1345836)]),
            (12, 16, 48, 1, [(1, 4740679), (2, 2712371), (10, 2276434), (18, 1541653)]),
            (26, 32, 80, 1, [(1, 4157331), (2, 3264687), (10, 2271251), (18, 1694982)]),
            (54, 64, 80, 1, [(1, 4020388), (2, 3195251), (10, 2291571), (18, 1815298)]),
            (55, 64, 80, 1, [(1, 3906453), (2, 3120785), (10, 2319126), (18, 1946039)]),
            (56, 64, 80, 1, [(1, 3772478), (2, 3033028), (10, 2374058), (18, 2094990)]),
            (57, 64, 80, 1, [(1, 3622001), (2, 2934752), (10, 2411243), (18, 2243138)]),
            (58, 64, 80, 1, [(1, 3452515), (2, 2824237), (10, 2453900), (18, 2401556)]),
            (59, 64, 80, 1, [(1, 3265418), (2, 2702570), (10, 2499999), (18, 2569795)]),
            (60, 64, 80, 1, [(1, 3056327), (2, 2566656), (10, 2537633), (18, 2739968)]),
            (61, 64, 80, 1, [(1, 2827697), (2, 2418706), (10, 2577555), (18, 2921175)]),
            (31, 32, 80, 1, [(1, 2711753), (2, 2369901), (10, 2597037), (18, 3265700)]),
        ]),
        ('27/2', '111/8', [
            (0, 2, 24, 0, [(1, 824895), (6, 225260), (7, 239051), (10, 1791121), (19, 221928)]),
            (2, 4, 24, 0, [(1, 3584334), (6, 908730), (7, 1649698), (10, 4284336), (19, 662195), (20, 1377636)]),
            (12, 16, 48, 1, [(1, 4740452), (2, 2974778), (10, 2332502), (18, 1580971)]),
            (52, 64, 80, 1, [(1, 4332951), (2, 3360089), (10, 2252624), (18, 1600803)]),
            (53, 64, 80, 1, [(1, 4297489), (2, 3358399), (10, 2304008), (18, 1731030)]),
            (54, 64, 80, 1, [(1, 4191640), (2, 3289609), (10, 2351398), (18, 1865683)]),
            (55, 64, 80, 1, [(1, 4071784), (2, 3212143), (10, 2379377), (18, 2000250)]),
            (56, 64, 80, 1, [(1, 3932620), (2, 3122151), (10, 2435662), (18, 2153642)]),
            (57, 64, 80, 1, [(1, 3774041), (2, 3019750), (10, 2474139), (18, 2306424)]),
            (58, 64, 80, 1, [(1, 3597397), (2, 2905970), (10, 2517570), (18, 2469446)]),
            (59, 64, 80, 1, [(1, 3400355), (2, 2779170), (10, 2565081), (18, 2641340)]),
            (60, 64, 80, 1, [(1, 3183814), (2, 2640347), (10, 2603450), (18, 2818039)]),
            (61, 64, 80, 1, [(1, 2943356), (2, 2486330), (10, 2644507), (18, 3003114)]),
            (31, 32, 80, 1, [(1, 2821987), (2, 2435732), (10, 2664442), (18, 3357944)]),
        ]),
        ('111/8', '14', [
            (0, 2, 24, 0, [(1, 834613), (6, 226861), (7, 241174), (10, 1816262), (19, 224162)]),
            (2, 4, 24, 0, [(1, 3623940), (6, 921121), (7, 1666426), (10, 4344693), (19, 669632), (20, 1388406)]),
            (12, 16, 48, 1, [(1, 4760366), (2, 3037390), (10, 2352518), (18, 1594095)]),
            (26, 32, 80, 1, [(1, 4446661), (2, 3333883), (10, 2352045), (18, 1758758)]),
            (54, 64, 80, 1, [(1, 4303769), (2, 3265490), (10, 2373373), (18, 1885005)]),
            (55, 64, 80, 1, [(1, 4176518), (2, 3185563), (10, 2401455), (18, 2019206)]),
            (56, 64, 80, 1, [(1, 4036070), (2, 3097972), (10, 2458220), (18, 2175051)]),
            (57, 64, 80, 1, [(1, 3873424), (2, 2996371), (10, 2497159), (18, 2329012)]),
            (58, 64, 80, 1, [(1, 3690129), (2, 2882064), (10, 2540899), (18, 2493178)]),
            (59, 64, 80, 1, [(1, 3489932), (2, 2757700), (10, 2588943), (18, 2667901)]),
            (30, 32, 80, 1, [(1, 3437888), (2, 2750739), (10, 2689140), (18, 3044488)]),
            (31, 32, 80, 1, [(1, 2895472), (2, 2416240), (10, 2689140), (18, 3391356)]),
        ]),
        ('14', '115/8', [
            (0, 2, 24, 0, [(1, 864129), (6, 231204), (7, 247244), (10, 1892251), (19, 231557)]),
            (4, 8, 48, 1, [(1, 1907981), (6, 622422), (7, 648771), (10, 1805511), (19, 420104), (20, 154296)]),
            (5, 8, 48, 1, [(1, 3654912), (6, 871018), (7, 1581199), (10, 2680439), (19, 673915), (20, 1268746)]),
            (12, 16, 48, 1, [(1, 3870483), (2, 4137099), (10, 2393657), (18, 1617578), (20, 91810)]),
            (52, 64, 80, 1, [(1, 4678651), (2, 3374276), (10, 2332440), (18, 1662830)]),
            (53, 64, 80, 1, [(1, 4637693), (2, 3370791), (10, 2385641), (18, 1796884)]),
            (108, 128, 80, 1, [(1, 4401191), (2, 3216604), (10, 2389653), (18, 1858111)]),
            (109, 128, 80, 1, [(1, 4339447), (2, 3179299), (10, 2412306), (18, 1928421)]),
            (55, 64, 80, 1, [(1, 4392217), (2, 3222601), (10, 2463745), (18, 2076469)]),
            (56, 64, 80, 1, [(1, 4242985), (2, 3132964), (10, 2521924), (18, 2237078)]),
            (57, 64, 80, 1, [(1, 4072197), (2, 3030337), (10, 2562220), (18, 2395979)]),
            (58, 64, 80, 1, [(1, 3881769), (2, 2916203), (10, 2606758), (18, 2565053)]),
            (59, 64, 80, 1, [(1, 3666828), (2, 2787326), (10, 2656288), (18, 2743740)]),
            (60, 64, 80, 1, [(1, 3430462), (2, 2646131), (10, 2695670), (18, 2927005)]),
            (61, 64, 80, 1, [(1, 3172175), (2, 2492354), (10, 2738364), (18, 3120950)]),
            (31, 32, 80, 1, [(1, 3037454), (2, 2439064), (10, 2758911), (18, 3489336)]),
        ]),
        ('115/8', '59/4', [
            (0, 2, 24, 0, [(1, 893670), (6, 235664), (7, 253402), (10, 1968773), (19, 239940)]),
            (4, 8, 48, 1, [(1, 1973751), (6, 638444), (7, 665114), (10, 1850770), (19, 435939), (20, 155777)]),
            (5, 8, 48, 1, [(1, 3771274), (6, 904064), (7, 1626172), (10, 2749560), (19, 701343), (20, 1296757)]),
            (12, 16, 48, 1, [(1, 1323514), (2, 6807874), (10, 2403466), (18, 1605856), (20, 328217)]),
            (52, 64, 80, 1, [(1, 4772575), (2, 3556388), (10, 2387070), (18, 1702449)]),
            (106, 128, 80, 1, [(1, 4599700), (2, 3458913), (10, 2400709), (18, 1764497)]),
            (107, 128, 80, 1, [(1, 4546190), (2, 3425453), (10, 2411963), (18, 1828084)]),
            (108, 128, 80, 1, [(1, 4488907), (2, 3389706), (10, 2445906), (18, 1902414)]),
            (109, 128, 80, 1, [(1, 4428554), (2, 3352252), (10, 2468743), (18, 1975080)]),
            (110, 128, 80, 1, [(1, 4359957), (2, 3309320), (10, 2480359), (18, 2043088)]),
            (111, 128, 80, 1, [(1, 4288021), (2, 3264544), (10, 2515648), (18, 2124468)]),
            (56, 64, 80, 1, [(1, 4328217), (2, 3301997), (10, 2580992), (18, 2290528)]),
            (57, 64, 80, 1, [(1, 4152195), (2, 3192609), (10, 2622570), (18, 2453776)]),
            (58, 64, 80, 1, [(1, 3955949), (2, 3070772), (10, 2667851), (18, 2625610)]),
            (59, 64, 80, 1, [(1, 3738681), (2, 2936376), (10, 2718817), (18, 2810676)]),
            (60, 64, 80, 1, [(1, 3497175), (2, 2787274), (10, 2758841), (18, 2998601)]),
            (61, 64, 80, 1, [(1, 3231420), (2, 2623451), (10, 2802669), (18, 3195999)]),
            (31, 32, 80, 1, [(1, 3095049), (2, 2568172), (10, 2823657), (18, 3575836)]),
        ]),
        ('59/4', '121/8', [
            (0, 2, 24, 0, [(1, 923028), (6, 240384), (7, 259709), (10, 2045844), (19, 247778)]),
            (4, 8, 48, 1, [(1, 2039167), (6, 656145), (7, 682803), (10, 1895770), (19, 450894), (20, 157584)]),
            (5, 8, 48, 1, [(1, 3889923), (6, 935343), (7, 1668428), (10, 2818660), (19, 726351), (20, 1322964)]),
            (12, 16, 48, 1, [(1, 668617), (2, 7686021), (10, 2448353), (18, 1632511), (20, 405845)]),
            (52, 64, 80, 1, [(1, 4787440), (2, 3807918), (10, 2441517), (18, 1741538)]),
            (106, 128, 80, 1, [(1, 4612405), (2, 3702334), (10, 2455380), (18, 1805802)]),
            (107, 128, 80, 1, [(1, 4558831), (2, 3666506), (10, 2466953), (18, 1870460)]),
            (108, 128, 80, 1, [(1, 4502243), (2, 3628915), (10, 2502042), (18, 1947509)]),
            (109, 128, 80, 1, [(1, 4437378), (2, 3585457), (10, 2525035), (18, 2019939)]),
            (110, 128, 80, 1, [(1, 4369245), (2, 3540075), (10, 2536942), (18, 2090395)]),
            (111, 128, 80, 1, [(1, 4297249), (2, 3492132), (10, 2573308), (18, 2173296)]),
            (56, 64, 80, 1, [(1, 4337262), (2, 3532068), (10, 2639886), (18, 2343479)]),
            (57, 64, 80, 1, [(1, 4161179), (2, 3415223), (10, 2682739), (18, 2511095)]),
            (58, 64, 80, 1, [(1, 3964329), (2, 3284914), (10, 2728748), (18, 2688765)]),
            (59, 64, 80, 1, [(1, 3744181), (2, 3139241), (10, 2781178), (18, 2877197)]),
            (60, 64, 80, 1, [(1, 3502333), (2, 2979685), (10, 2821857), (18, 3068145)]),
            (61, 64, 80, 1, [(1, 3237073), (2, 2805320), (10, 2866850), (18, 3272415)]),
            (31, 32, 80, 1, [(1, 3098298), (2, 2744523), (10, 2888257), (18, 3660248)]),
        ]),
        ('121/8', '31/2', [
            (0, 2, 24, 0, [(1, 952829), (6, 244468), (7, 265681), (10, 2123611), (19, 255597)]),
            (4, 8, 48, 1, [(1, 2104639), (6, 674362), (7, 699949), (10, 1940756), (19, 466068), (20, 158045)]),
            (5, 8, 48, 1, [(1, 4006675), (6, 967744), (7, 1711982), (10, 2887616), (19, 752084), (20, 1348732)]),
            (24, 32, 80, 1, [(2, 5027092), (6, 1031999), (10, 2779763), (18, 1771430), (19, 594516), (20, 1329268)]),
            (25, 32, 80, 1, [(1, 687486), (2, 7927976), (10, 2433274), (18, 1594409), (20, 363437)]),
            (52, 64, 80, 1, [(1, 687486), (2, 7927976), (10, 2425319), (18, 1703000), (20, 387889)]),
            (106, 128, 80, 1, [(1, 4630787), (2, 3941711), (10, 2509834), (18, 1848004)]),
            (107, 128, 80, 1, [(1, 4577914), (2, 3904344), (10, 2521687), (18, 1915061)]),
            (108, 128, 80, 1, [(1, 4519289), (2, 3862855), (10, 2557925), (18, 1993659)]),
            (109, 128, 80, 1, [(1, 4456752), (2, 3818663), (10, 2581049), (18, 2068549)]),
            (110, 128, 80, 1, [(1, 4388423), (2, 3770314), (10, 2593278), (18, 2140264)]),
            (111, 128, 80, 1, [(1, 4314235), (2, 3717772), (10, 2630805), (18, 2224827)]),
            (112, 128, 80, 1, [(1, 4236443), (2, 3662938), (10, 2655448), (18, 2306825)]),
            (113, 128, 80, 1, [(1, 4152539), (2, 3603732), (10, 2668025), (18, 2384825)]),
            (57, 64, 80, 1, [(1, 4177649), (2, 3635949), (10, 2742743), (18, 2571665)]),
            (58, 64, 80, 1, [(1, 3977990), (2, 3495461), (10, 2789446), (18, 2752337)]),
            (59, 64, 80, 1, [(1, 3756927), (2, 3340311), (10, 2843322), (18, 2945901)]),
            (60, 64, 80, 1, [(1, 3511294), (2, 3168195), (10, 2884661), (18, 3141782)]),
            (61, 64, 80, 1, [(1, 3242656), (2, 2980569), (10, 2930799), (18, 3349771)]),
            (31, 32, 80, 1, [(1, 3105634), (2, 2917630), (10, 2952667), (18, 3747891)]),
        ]),
        ('31/2', '127/8', [
            (0, 2, 24, 0, [(1, 982418), (6, 248870), (7, 271743), (10, 2201897), (19, 262799)]),
            (4, 8, 48, 1, [(1, 2171096), (6, 689223), (7, 716306), (10, 1985625), (19, 479649), (20, 160594)]),
            (5, 8, 48, 1, [(1, 4126120), (6, 1000342), (7, 1755984), (10, 2956326), (19, 775548), (20, 1375945)]),
            (24, 32, 80, 1, [(2, 5169711), (6, 1067251), (10, 2845825), (18, 1816258), (19, 613558), (20, 1355997)]),
            (25, 32, 80, 1, [(1, 725868), (2, 8145204), (10, 2489769), (18, 1632804), (20, 366508)]),
            (52, 64, 80, 1, [(1, 725868), (2, 8145204), (10, 2481450), (18, 1744398), (20, 391264)]),
            (106, 128, 80, 1, [(1, 4858304), (2, 3976549), (10, 2569298), (18, 1895510)]),
            (107, 128, 80, 1, [(1, 4801006), (2, 3937488), (10, 2581493), (18, 1963873)]),
            (108, 128, 80, 1, [(1, 4739606), (2, 3895668), (10, 2618918), (18, 2044164)]),
            (109, 128, 80, 1, [(1, 4672201), (2, 3849644), (10, 2642295), (18, 2120376)]),
            (110, 128, 80, 1, [(1, 4601207), (2, 3801486), (10, 2654840), (18, 2194843)]),
            (111, 128, 80, 1, [(1, 4523939), (2, 3748939), (10, 2693659), (18, 2282694)]),
            (112, 128, 80, 1, [(1, 4442424), (2, 3693601), (10, 2718478), (18, 2366124)]),
            (113, 128, 80, 1, [(1, 4354546), (2, 3633920), (10, 2731408), (18, 2445644)]),
            (57, 64, 80, 1, [(1, 4378108), (2, 3664248), (10, 2808206), (18, 2636335)]),
            (58, 64, 80, 1, [(1, 4171189), (2, 3524514), (10, 2855771), (18, 2823564)]),
            (59, 64, 80, 1, [(1, 3936696), (2, 3366037), (10, 2911266), (18, 3022807)]),
            (60, 64, 80, 1, [(1, 3681234), (2, 3194010), (10, 2953303), (18, 3224109)]),
            (61, 64, 80, 1, [(1, 3398808), (2, 3004246), (10, 3000759), (18, 3438147)]),
            (31, 32, 80, 1, [(1, 3249909), (2, 2936784), (10, 3023080), (18, 3845749)]),
        ]),
        ('127/8', '65/4', [
            (0, 2, 24, 0, [(1, 1011852), (6, 253431), (7, 277774), (10, 2243445), (19, 271061)]),
            (4, 8, 48, 1, [(1, 2237216), (6, 706167), (7, 732748), (10, 2029947), (19, 495297), (20, 161659)]),
            (5, 8, 48, 1, [(1, 4244081), (6, 1033043), (7, 1798630), (10, 3024607), (19, 802163), (20, 1400824)]),
            (24, 32, 80, 1, [(2, 5310730), (6, 1103212), (10, 2911237), (18, 1859842), (19, 635691), (20, 1379364)]),
            (25, 32, 80, 1, [(2, 9090391), (6, 36538), (10, 2530167), (18, 1655059), (20, 414548)]),
            (52, 64, 80, 1, [(1, 746306), (2, 8390101), (10, 2534416), (18, 1781803), (20, 405020)]),
            (106, 128, 80, 1, [(1, 5004167), (2, 4099062), (10, 2624519), (18, 1937648)]),
            (107, 128, 80, 1, [(1, 4945230), (2, 4058776), (10, 2637038), (18, 2007135)]),
            (108, 128, 80, 1, [(1, 4882878), (2, 4016384), (10, 2675642), (18, 2090282)]),
            (109, 128, 80, 1, [(1, 4811456), (2, 3967444), (10, 2699153), (18, 2167599)]),
            (110, 128, 80, 1, [(1, 4738421), (2, 3917776), (10, 2712027), (18, 2243293)]),
            (111, 128, 80, 1, [(1, 4659387), (2, 3864087), (10, 2752047), (18, 2334227)]),
            (112, 128, 80, 1, [(1, 4575477), (2, 3807062), (10, 2777035), (18, 2418877)]),
            (113, 128, 80, 1, [(1, 4485294), (2, 3745816), (10, 2790274), (18, 2501201)]),
            (57, 64, 80, 1, [(1, 4509015), (2, 3776721), (10, 2869168), (18, 2696940)]),
            (58, 64, 80, 1, [(1, 4293535), (2, 3630778), (10, 2917407), (18, 2887131)]),
            (59, 64, 80, 1, [(1, 4054384), (2, 3469162), (10, 2974430), (18, 3091578)]),
            (60, 64, 80, 1, [(1, 3786217), (2, 3287909), (10, 3017120), (18, 3296073)]),
            (61, 64, 80, 1, [(1, 3494658), (2, 3091761), (10, 3065783), (18, 3515573)]),
            (31, 32, 80, 1, [(1, 3343737), (2, 3024093), (10, 3088564), (18, 3933510)]),
        ]),
        ('65/4', '67/4', [
            (0, 2, 24, 0, [(1, 1051369), (6, 259434), (7, 285678), (10, 2273279), (19, 281986)]),
            (4, 8, 48, 1, [(1, 2325222), (6, 729534), (7, 755328), (10, 2088470), (19, 516289), (20, 163585)]),
            (5, 8, 48, 1, [(1, 4400623), (6, 1076157), (7, 1855774), (10, 3115167), (19, 837581), (20, 1435183)]),
            (24, 32, 80, 1, [(2, 5497147), (6, 1150981), (10, 2997894), (18, 1918875), (19, 665336), (20, 1413397)]),
            (25, 32, 80, 1, [(2, 9438341), (6, 32564), (10, 2599965), (18, 1700679), (20, 437210)]),
            (104, 128, 80, 1, [(1, 651792), (2, 8720640), (10, 2557918), (18, 1752549), (20, 415161)]),
            (105, 128, 80, 1, [(1, 5253945), (2, 4303592), (10, 2664207), (18, 1914367)]),
            (106, 128, 80, 1, [(1, 5195339), (2, 4263226), (10, 2697587), (18, 1991746)]),
            (107, 128, 80, 1, [(1, 5135220), (2, 4222161), (10, 2710497), (18, 2064004)]),
            (108, 128, 80, 1, [(1, 5068560), (2, 4176526), (10, 2750585), (18, 2149092)]),
            (109, 128, 80, 1, [(1, 4998027), (2, 4128491), (10, 2774346), (18, 2230672)]),
            (110, 128, 80, 1, [(1, 4920084), (2, 4075165), (10, 2787659), (18, 2307972)]),
            (111, 128, 80, 1, [(1, 4838096), (2, 4019293), (10, 2829289), (18, 2401102)]),
            (112, 128, 80, 1, [(1, 4751445), (2, 3960349), (10, 2854513), (18, 2488827)]),
            (113, 128, 80, 1, [(1, 4655575), (2, 3894926), (10, 2868192), (18, 2572889)]),
            (114, 128, 80, 1, [(1, 4555032), (2, 3826390), (10, 2899189), (18, 2667045)]),
            (115, 128, 80, 1, [(1, 4449796), (2, 3754912), (10, 2938281), (18, 2768907)]),
            (58, 64, 80, 1, [(1, 4455853), (2, 3774727), (10, 2999002), (18, 2970358)]),
            (59, 64, 80, 1, [(1, 4207409), (2, 3606484), (10, 3058058), (18, 3181121)]),
            (60, 64, 80, 1, [(1, 3930612), (2, 3419282), (10, 3101607), (18, 3393324)]),
            (61, 64, 80, 1, [(1, 3625405), (2, 3213095), (10, 3151925), (18, 3617712)]),
            (31, 32, 80, 1, [(1, 3466475), (2, 3141205), (10, 3175315), (18, 4050051)]),
        ]),
        ('67/4', '69/4', [
            (0, 2, 24, 0, [(1, 1091285), (6, 264869), (7, 293177), (10, 2299390), (19, 292101)]),
            (4, 8, 48, 1, [(1, 2413976), (6, 751890), (7, 776218), (10, 2146949), (19, 535657), (20, 164113)]),
            (5, 8, 48, 1, [(1, 4560032), (6, 1120163), (7, 1911922), (10, 3205546), (19, 870830), (20, 1467442)]),
            (24, 32, 80, 1, [(2, 5686696), (6, 1200613), (10, 3084425), (18, 1976866), (19, 692897), (20, 1444408)]),
            (25, 32, 80, 1, [(2, 9782856), (6, 36392), (10, 2670860), (18, 1747269), (20, 463158)]),
            (104, 128, 80, 1, [(1, 727708), (2, 8988576), (10, 2628610), (18, 1801140), (20, 437330)]),
            (105, 128, 80, 1, [(1, 5535305), (2, 4377854), (10, 2739357), (18, 1968541)]),
            (106, 128, 80, 1, [(1, 5476810), (2, 4339181), (10, 2773315), (18, 2048774)]),
            (107, 128, 80, 1, [(1, 5414548), (2, 4298216), (10, 2786633), (18, 2123920)]),
            (108, 128, 80, 1, [(1, 5342238), (2, 4250244), (10, 2828400), (18, 2211096)]),
            (109, 128, 80, 1, [(1, 5265836), (2, 4199774), (10, 2852368), (18, 2294203)]),
            (110, 128, 80, 1, [(1, 5184424), (2, 4146109), (10, 2866100), (18, 2374584)]),
            (111, 128, 80, 1, [(1, 5098155), (2, 4089244), (10, 2909410), (18, 2469972)]),
            (112, 128, 80, 1, [(1, 5002285), (2, 4025877), (10, 2934913), (18, 2559350)]),
            (113, 128, 80, 1, [(1, 4904048), (2, 3961378), (10, 2949027), (18, 2646725)]),
            (114, 128, 80, 1, [(1, 4798321), (2, 3891852), (10, 2981411), (18, 2744743)]),
            (115, 128, 80, 1, [(1, 4687540), (2, 3819140), (10, 3021132), (18, 2848595)]),
            (58, 64, 80, 1, [(1, 4693006), (2, 3838637), (10, 3083670), (18, 3056096)]),
            (59, 64, 80, 1, [(2, 8718109), (10, 2909283), (18, 2882999)]),
            (60, 64, 80, 1, [(2, 8264102), (10, 2950410), (18, 3075296)]),
            (61, 64, 80, 1, [(2, 7763783), (10, 2998563), (18, 3278975)]),
            (31, 32, 80, 1, [(1, 3645553), (2, 3190226), (10, 3265390), (18, 4168164)]),
        ]),
        ('69/4', '71/4', [
            (0, 2, 24, 0, [(1, 1131385), (6, 270535), (7, 300894), (10, 2324743), (19, 303407)]),
            (4, 8, 48, 1, [(1, 2503173), (6, 774279), (7, 798742), (10, 2204945), (19, 557576), (20, 166675)]),
            (5, 8, 48, 1, [(1, 4718194), (6, 1165191), (7, 1969903), (10, 3295651), (19, 908317), (20, 1514341)]),
            (24, 32, 80, 1, [(2, 5875436), (6, 1249047), (10, 3170712), (18, 2035202), (19, 724266), (20, 1499436)]),
            (25, 32, 80, 1, [(2, 10142396), (6, 32061), (10, 2739313), (18, 1792777), (20, 479961)]),
            (104, 128, 80, 1, [(1, 640432), (2, 9433308), (10, 2694129), (18, 1846817), (20, 458998)]),
            (105, 128, 80, 1, [(1, 634078), (2, 9354244), (10, 2723401), (18, 1921110), (20, 477407)]),
            (106, 128, 80, 1, [(1, 5610118), (2, 4569466), (10, 2844048), (18, 2101591)]),
            (107, 128, 80, 1, [(1, 5544297), (2, 4524753), (10, 2857790), (18, 2178157)]),
            (108, 128, 80, 1, [(1, 5471239), (2, 4475010), (10, 2901132), (18, 2268663)]),
            (109, 128, 80, 1, [(1, 5393060), (2, 4421895), (10, 2925273), (18, 2353160)]),
            (110, 128, 80, 1, [(1, 5310468), (2, 4365964), (10, 2939403), (18, 2436543)]),
            (111, 128, 80, 1, [(1, 5219848), (2, 4304371), (10, 2984331), (18, 2534031)]),
            (112, 128, 80, 1, [(1, 5124573), (2, 4239855), (10, 3010046), (18, 2626470)]),
            (113, 128, 80, 1, [(1, 5021668), (2, 4170091), (10, 3024597), (18, 2715519)]),
            (114, 128, 80, 1, [(1, 4913601), (2, 4097104), (10, 3058335), (18, 2817311)]),
            (115, 128, 80, 1, [(1, 4797666), (2, 4018614), (10, 3098611), (18, 2922977)]),
            (58, 64, 80, 1, [(2, 9451341), (10, 2926947), (18, 2763343)]),
            (59, 64, 80, 1, [(2, 9024070), (10, 2985476), (18, 2960312)]),
            (60, 64, 80, 1, [(2, 8547968), (10, 3027377), (18, 3157848)]),
            (61, 64, 80, 1, [(2, 8032165), (10, 3077131), (18, 3369150)]),
            (31, 32, 80, 1, [(1, 3727167), (2, 3353700), (10, 3349730), (18, 4279367)]),
        ]),
        ('71/4', '73/4', [
            (0, 2, 24, 0, [(1, 1171791), (6, 275636), (7, 308174), (10, 2349652), (19, 313860)]),
            (4, 8, 48, 1, [(1, 2593203), (6, 795548), (7, 819452), (10, 2262914), (19, 577734), (20, 167741)]),
            (5, 8, 48, 1, [(1, 4879748), (6, 1208285), (7, 2024526), (10, 3385630), (19, 943047), (20, 1552155)]),
            (24, 32, 80, 1, [(2, 6068286), (6, 1297443), (10, 3256752), (18, 2092169), (19, 753176), (20, 1537106)]),
            (25, 32, 80, 1, [(2, 10497702), (6, 32266), (10, 2809013), (18, 1838008), (20, 481867)]),
            (104, 128, 80, 1, [(1, 643795), (2, 9774177), (10, 2762472), (18, 1892698), (20, 460800)]),
            (105, 128, 80, 1, [(1, 637527), (2, 9694416), (10, 2792971), (18, 1969830), (20, 479522)]),
            (106, 128, 80, 1, [(1, 5643927), (2, 4885903), (10, 2914262), (18, 2153465)]),
            (107, 128, 80, 1, [(1, 5577762), (2, 4838053), (10, 2928428), (18, 2231377)]),
            (108, 128, 80, 1, [(1, 5502183), (2, 4783163), (10, 2973380), (18, 2323728)]),
            (109, 128, 80, 1, [(1, 5424389), (2, 4727100), (10, 2997674), (18, 2410989)]),
            (110, 128, 80, 1, [(1, 5341402), (2, 4667289), (10, 3012234), (18, 2495833)]),
            (111, 128, 80, 1, [(1, 5250904), (2, 4601951), (10, 3058875), (18, 2596902)]),
            (112, 128, 80, 1, [(1, 5152744), (2, 4531083), (10, 3084716), (18, 2690734)]),
            (113, 128, 80, 1, [(1, 5049528), (2, 4456832), (10, 3099676), (18, 2782947)]),
            (114, 128, 80, 1, [(1, 4938355), (2, 4376587), (10, 3134740), (18, 2885144)]),
            (115, 128, 80, 1, [(2, 9699742), (10, 2943823), (18, 2646378)]),
            (58, 64, 80, 1, [(2, 9750789), (10, 3004970), (18, 2838192)]),
            (59, 64, 80, 1, [(2, 9304466), (10, 3065527), (18, 3041001)]),
            (60, 64, 80, 1, [(2, 8817538), (10, 3108254), (18, 3244011)]),
            (61, 64, 80, 1, [(2, 8278382), (10, 3159674), (18, 3461512)]),
            (31, 32, 80, 1, [(2, 8083583), (10, 3183024), (18, 3874378)]),
        ]),
        ('73/4', '75/4', [
            (0, 2, 24, 0, [(1, 1212230), (6, 280847), (7, 315672), (10, 2373902), (19, 324587)]),
            (2, 4, 24, 0, [(2, 6493742), (6, 1137992), (7, 1990255), (10, 5372626), (19, 728478), (20, 1521914)]),
            (24, 32, 80, 1, [(2, 6259219), (6, 1346314), (10, 3342577), (18, 2150999), (19, 783085), (20, 1568324)]),
            (25, 32, 80, 1, [(2, 10853441), (6, 28627), (10, 2878145), (18, 1884109), (20, 476901)]),
            (104, 128, 80, 1, [(1, 569698), (2, 10196647), (10, 2828931), (18, 1939323), (20, 459838)]),
            (105, 128, 80, 1, [(1, 563996), (2, 10110141), (10, 2860677), (18, 2018061), (20, 478446)]),
            (106, 128, 80, 1, [(1, 5572429), (2, 5302645), (10, 2982182), (18, 2202823)]),
            (107, 128, 80, 1, [(1, 5506101), (2, 5249907), (10, 2996720), (18, 2283476)]),
            (108, 128, 80, 1, [(1, 5434573), (2, 5193055), (10, 3043350), (18, 2379190)]),
            (109, 128, 80, 1, [(1, 5355653), (2, 5130253), (10, 3067692), (18, 2467732)]),
            (110, 128, 80, 1, [(1, 5271542), (2, 5063387), (10, 3082671), (18, 2554026)]),
            (111, 128, 80, 1, [(1, 5179955), (2, 4990526), (10, 3130901), (18, 2657086)]),
            (112, 128, 80, 1, [(1, 5085904), (2, 4916137), (10, 3156953), (18, 2753935)]),
            (113, 128, 80, 1, [(1, 4984191), (2, 4835567), (10, 3172339), (18, 2847727)]),
            (57, 64, 80, 1, [(2, 10453401), (10, 3035699), (18, 2728181)]),
            (58, 64, 80, 1, [(2, 10039691), (10, 3084775), (18, 2920854)]),
            (59, 64, 80, 1, [(2, 9574747), (10, 3147435), (18, 3128492)]),
            (60, 64, 80, 1, [(2, 9072297), (10, 3191017), (18, 3337534)]),
            (61, 64, 80, 1, [(2, 8515537), (10, 3244166), (18, 3561861)]),
            (31, 32, 80, 1, [(2, 8313410), (10, 3268133), (18, 3987387)]),
        ]),
        ('75/4', '77/4', [
            (0, 2, 24, 0, [(1, 1252941), (6, 285641), (7, 322698), (10, 2397783), (19, 335375)]),
            (2, 4, 24, 0, [(2, 6691681), (6, 1179511), (7, 2043855), (10, 5430927), (19, 756931), (20, 1553159)]),
            (24, 32, 80, 1, [(2, 6447929), (6, 1395171), (10, 3428276), (18, 2208422), (19, 813753), (20, 1600201)]),
            (25, 32, 80, 1, [(2, 11209045), (6, 24743), (10, 2946721), (18, 1927806), (20, 475857)]),
            (52, 64, 80, 1, [(2, 11281979), (10, 2927744), (18, 2049827), (20, 483335)]),
            (106, 128, 80, 1, [(1, 5548310), (2, 5679615), (10, 3050359), (18, 2251968)]),
            (107, 128, 80, 1, [(1, 5480323), (2, 5621150), (10, 3065315), (18, 2333908)]),
            (108, 128, 80, 1, [(1, 5409191), (2, 5560337), (10, 3113508), (18, 2431380)]),
            (109, 128, 80, 1, [(1, 5331523), (2, 5493935), (10, 3138038), (18, 2522686)]),
            (110, 128, 80, 1, [(1, 5245691), (2, 5420257), (10, 3153442), (18, 2610355)]),
            (111, 128, 80, 1, [(1, 5157425), (2, 5345009), (10, 3203358), (18, 2716963)]),
            (112, 128, 80, 1, [(2, 10846158), (10, 3009430), (18, 2507464)]),
            (113, 128, 80, 1, [(2, 10673657), (10, 3024141), (18, 2593808)]),
            (57, 64, 80, 1, [(2, 10763879), (10, 3113068), (18, 2800089)]),
            (58, 64, 80, 1, [(2, 10332663), (10, 3163006), (18, 2996356)]),
            (59, 64, 80, 1, [(2, 9858101), (10, 3227802), (18, 3211710)]),
            (60, 64, 80, 1, [(2, 9329389), (10, 3272166), (18, 3424692)]),
            (61, 64, 80, 1, [(2, 8760130), (10, 3327044), (18, 3655445)]),
            (31, 32, 80, 1, [(2, 8550512), (10, 3351630), (18, 4092859)]),
        ]),
        ('77/4', '79/4', [
            (0, 2, 24, 0, [(1, 1293553), (6, 290577), (7, 329878), (10, 2421090), (19, 346458)]),
            (2, 4, 24, 0, [(2, 6893415), (6, 1218946), (7, 2094319), (10, 5488198), (19, 785725), (20, 1580825)]),
            (24, 32, 80, 1, [(2, 6640091), (6, 1443751), (10, 3513791), (18, 2265147), (19, 845092), (20, 1629725)]),
            (25, 32, 80, 1, [(2, 11573559), (6, 20627), (10, 3014687), (18, 1971938), (20, 469448)]),
            (52, 64, 80, 1, [(2, 11634242), (10, 2997255), (18, 2099324), (20, 480943)]),
            (106, 128, 80, 1, [(1, 400710), (2, 10863422), (10, 3029330), (18, 2195105), (20, 498766)]),
            (107, 128, 80, 1, [(1, 2862485), (2, 8432175), (10, 3087732), (18, 2327628), (20, 261365)]),
            (108, 128, 80, 1, [(1, 5453703), (2, 5865878), (10, 3184495), (18, 2485799)]),
            (109, 128, 80, 1, [(1, 5375481), (2, 5795849), (10, 3209146), (18, 2578383)]),
            (110, 128, 80, 1, [(1, 5289663), (2, 5718914), (10, 3224945), (18, 2669039)]),
            (111, 128, 80, 1, [(2, 11350352), (10, 3056960), (18, 2478610)]),
            (112, 128, 80, 1, [(2, 11177494), (10, 3081531), (18, 2568938)]),
            (113, 128, 80, 1, [(2, 10990182), (10, 3096670), (18, 2656853)]),
            (57, 64, 80, 1, [(2, 11081341), (10, 3188260), (18, 2867201)]),
            (58, 64, 80, 1, [(2, 10642410), (10, 3239103), (18, 3070112)]),
            (59, 64, 80, 1, [(2, 10148120), (10, 3305966), (18, 3289694)]),
            (60, 64, 80, 1, [(2, 9607002), (10, 3351140), (18, 3509904)]),
            (61, 64, 80, 1, [(2, 9018714), (10, 3407778), (18, 3746999)]),
            (31, 32, 80, 1, [(2, 8801163), (10, 3432944), (18, 4196076)]),
        ]),
        ('79/4', '81/4', [
            (0, 2, 24, 0, [(1, 1334027), (6, 295757), (7, 337214), (10, 2443854), (19, 357626)]),
            (2, 4, 24, 0, [(2, 7091745), (6, 1261806), (7, 2148163), (10, 5544211), (19, 815853), (20, 1610087)]),
            (24, 32, 80, 1, [(2, 6830133), (6, 1493931), (10, 3599045), (18, 2322728), (19, 877357), (20, 1659386)]),
            (25, 32, 80, 1, [(2, 11937256), (6, 16315), (10, 3082105), (18, 2015185), (20, 468896)]),
            (52, 64, 80, 1, [(2, 11937256), (6, 16315), (10, 3072598), (18, 2155273), (20, 503279)]),
            (106, 128, 80, 1, [(1, 316365), (2, 11296222), (10, 3095702), (18, 2241422), (20, 504941)]),
            (107, 128, 80, 1, [(1, 312606), (2, 11182064), (10, 3111007), (18, 2323477), (20, 523475)]),
            (108, 128, 80, 1, [(1, 5550757), (2, 6124351), (10, 3255902), (18, 2540465)]),
            (109, 128, 80, 1, [(2, 12024722), (10, 3062243), (18, 2353620)]),
            (110, 128, 80, 1, [(2, 11865109), (10, 3077395), (18, 2435889)]),
            (111, 128, 80, 1, [(2, 11696983), (10, 3127299), (18, 2536286)]),
            (112, 128, 80, 1, [(2, 11514052), (10, 3151963), (18, 2627945)]),
            (113, 128, 80, 1, [(2, 11321072), (10, 3167518), (18, 2717359)]),
            (57, 64, 80, 1, [(2, 11419357), (10, 3261877), (18, 2934876)]),
            (58, 64, 80, 1, [(2, 10961647), (10, 3313465), (18, 3141068)]),
            (59, 64, 80, 1, [(2, 10451864), (10, 3382437), (18, 3366466)]),
            (60, 64, 80, 1, [(2, 9893207), (10, 3428347), (18, 3592063)]),
            (61, 64, 80, 1, [(2, 9274894), (10, 3486710), (18, 3833488)]),
            (31, 32, 80, 1, [(2, 9048849), (10, 3512487), (18, 4293891)]),
        ]),
        ('81/4', '167/8', [
            (0, 2, 24, 0, [(1, 1384712), (6, 302088), (7, 346227), (10, 2471681), (19, 370355)]),
            (2, 4, 24, 0, [(2, 7339795), (6, 1312894), (7, 2211188), (10, 5612911), (19, 850588), (20, 1643859)]),
            (24, 32, 80, 1, [(2, 7067513), (6, 1555580), (10, 3705445), (18, 2392533), (19, 914945), (20, 1694653)]),
            (25, 32, 80, 1, [(2, 12380339), (6, 15054), (10, 3167652), (18, 2070650), (20, 489608)]),
            (104, 128, 80, 1, [(2, 12235926), (6, 15052), (10, 3103424), (18, 2119211), (20, 501906)]),
            (105, 128, 80, 1, [(1, 294991), (2, 11861823), (10, 3145517), (18, 2212600), (20, 508296)]),
            (106, 128, 80, 1, [(1, 291724), (2, 11752524), (10, 3181427), (18, 2302117), (20, 528924)]),
            (107, 128, 80, 1, [(1, 288097), (2, 11629867), (10, 3197254), (18, 2385781), (20, 548205)]),
            (108, 128, 80, 1, [(2, 12617892), (10, 3124169), (18, 2329938)]),
            (109, 128, 80, 1, [(2, 12464416), (10, 3147405), (18, 2416627)]),
            (110, 128, 80, 1, [(2, 12300418), (10, 3163040), (18, 2501956)]),
            (111, 128, 80, 1, [(2, 12126060), (10, 3215077), (18, 2604704)]),
            (112, 128, 80, 1, [(2, 11937426), (10, 3239908), (18, 2699460)]),
            (113, 128, 80, 1, [(2, 11737375), (10, 3255989), (18, 2790629)]),
            (57, 64, 80, 1, [(2, 11837767), (10, 3353759), (18, 3014517)]),
            (58, 64, 80, 1, [(2, 11357829), (10, 3406371), (18, 3226228)]),
            (59, 64, 80, 1, [(2, 10833831), (10, 3478045), (18, 3460041)]),
            (60, 64, 80, 1, [(2, 10248627), (10, 3524848), (18, 3689889)]),
            (61, 64, 80, 1, [(2, 9610414), (10, 3585445), (18, 3940241)]),
            (31, 32, 80, 1, [(2, 9374088), (10, 3611957), (18, 4413513)]),
        ]),
        ('167/8', '43/2', [
            (0, 2, 24, 0, [(1, 1435223), (6, 308760), (7, 355538), (10, 2498727), (19, 384770)]),
            (2, 4, 24, 0, [(2, 7592171), (6, 1364715), (7, 2276743), (10, 5679925), (19, 890364), (20, 1679408)]),
            (24, 32, 80, 1, [(2, 7309514), (6, 1615954), (10, 3811600), (18, 2462873), (19, 957411), (20, 1730430)]),
            (25, 32, 80, 1, [(2, 12852599), (6, 3584), (10, 3250307), (18, 2123546), (20, 504625)]),
            (104, 128, 80, 1, [(2, 12700083), (6, 3585), (10, 3184532), (18, 2174274), (20, 516926)]),
            (105, 128, 80, 1, [(2, 12589979), (6, 3583), (10, 3223323), (18, 2263882), (20, 538467)]),
            (106, 128, 80, 1, [(1, 69257), (2, 12411549), (10, 3260858), (18, 2357602), (20, 556727)]),
            (107, 128, 80, 1, [(2, 12362477), (10, 3274562), (18, 2441036), (20, 577243)]),
            (108, 128, 80, 1, [(2, 13067416), (10, 3209378), (18, 2394375)]),
            (109, 128, 80, 1, [(2, 12908560), (10, 3232714), (18, 2482632)]),
            (110, 128, 80, 1, [(2, 12734072), (10, 3248869), (18, 2569720)]),
            (111, 128, 80, 1, [(2, 12549991), (10, 3303046), (18, 2676481)]),
            (112, 128, 80, 1, [(2, 12354721), (10, 3328067), (18, 2772968)]),
            (113, 128, 80, 1, [(2, 12154365), (10, 3344625), (18, 2869193)]),
            (57, 64, 80, 1, [(2, 12250695), (10, 3445891), (18, 3098287)]),
            (58, 64, 80, 1, [(2, 11753805), (10, 3499517), (18, 3315917)]),
            (59, 64, 80, 1, [(2, 11204696), (10, 3573894), (18, 3556841)]),
            (60, 64, 80, 1, [(2, 10597518), (10, 3621644), (18, 3793152)]),
            (61, 64, 80, 1, [(2, 9934890), (10, 3684510), (18, 4051055)]),
            (31, 32, 80, 1, [(2, 9687868), (10, 3711790), (18, 4538050)]),
        ]),
        ('43/2', '22', [
            (0, 2, 24, 0, [(1, 1476644), (6, 311528), (7, 362032), (10, 2520127), (19, 394456)]),
            (2, 4, 24, 0, [(2, 7788787), (6, 1405290), (7, 2326677), (10, 5732523), (19, 919088), (20, 1705683)]),
            (12, 16, 48, 1, [(2, 13208233), (10, 3417094), (18, 2272582), (20, 552792)]),
            (52, 64, 80, 1, [(2, 13208233), (10, 3308515), (18, 2316372), (20, 557882)]),
            (106, 128, 80, 1, [(2, 12825040), (10, 3327955), (18, 2403453), (20, 578924)]),
            (107, 128, 80, 1, [(2, 12693521), (10, 3344658), (18, 2491278), (20, 600147)]),
            (108, 128, 80, 1, [(2, 13426252), (10, 3277148), (18, 2442761)]),
            (109, 128, 80, 1, [(2, 13258209), (10, 3300605), (18, 2532156)]),
            (110, 128, 80, 1, [(2, 13085528), (10, 3317144), (18, 2622030)]),
            (111, 128, 80, 1, [(2, 12891311), (10, 3373069), (18, 2730690)]),
            (56, 64, 80, 1, [(2, 13046970), (10, 3454074), (18, 2945354)]),
            (57, 64, 80, 1, [(2, 12589081), (10, 3519291), (18, 3162291)]),
            (58, 64, 80, 1, [(2, 12078578), (10, 3573681), (18, 3384746)]),
            (59, 64, 80, 1, [(2, 11508444), (10, 3650258), (18, 3629659)]),
            (30, 32, 80, 1, [(2, 11459143), (10, 3791380), (18, 4151510)]),
            (31, 32, 80, 1, [(2, 9938480), (10, 3791381), (18, 4633526)]),
        ]),
        ('22', '181/8', [
            (0, 2, 24, 0, [(1, 1527823), (6, 316246), (7, 370986), (10, 2546003), (19, 408003)]),
            (2, 4, 24, 0, [(2, 8036083), (6, 1458993), (7, 2391936), (10, 5796867), (19, 957345), (20, 1739140)]),
            (24, 32, 80, 1, [(2, 7736194), (6, 1728190), (10, 4001910), (18, 2588846), (19, 1029287), (20, 1794433)]),
            (25, 32, 80, 1, [(2, 13664921), (10, 3401426), (18, 2218990), (20, 534523)]),
            (104, 128, 80, 1, [(2, 13507312), (10, 3332935), (18, 2272575), (20, 547500)]),
            (105, 128, 80, 1, [(2, 13393037), (10, 3374932), (18, 2367184), (20, 570368)]),
            (106, 128, 80, 1, [(2, 13267887), (10, 3412120), (18, 2462260), (20, 593345)]),
            (107, 128, 80, 1, [(2, 13134146), (10, 3429308), (18, 2553203), (20, 615338)]),
            (108, 128, 80, 1, [(2, 13873953), (10, 3361801), (18, 2504073)]),
            (109, 128, 80, 1, [(2, 13707201), (10, 3385365), (18, 2596434)]),
            (110, 128, 80, 1, [(2, 13518501), (10, 3402425), (18, 2687994)]),
            (111, 128, 80, 1, [(2, 13329607), (10, 3460645), (18, 2800694)]),
            (112, 128, 80, 1, [(2, 13118013), (10, 3485882), (18, 2901629)]),
            (113, 128, 80, 1, [(2, 12894194), (10, 3503398), (18, 3001130)]),
            (57, 64, 80, 1, [(2, 13004999), (10, 3610993), (18, 3242327)]),
            (58, 64, 80, 1, [(2, 12471486), (10, 3666412), (18, 3470518)]),
            (59, 64, 80, 1, [(2, 11887051), (10, 3745817), (18, 3724252)]),
            (30, 32, 80, 1, [(2, 11837349), (10, 3890966), (18, 4258301)]),
            (31, 32, 80, 1, [(2, 10258195), (10, 3890969), (18, 4755372)]),
        ]),
        ('181/8', '93/4', [
            (0, 2, 24, 0, [(1, 1578728), (6, 320104), (7, 379538), (10, 2571553), (19, 421132)]),
            (2, 4, 24, 0, [(2, 8287678), (6, 1510598), (7, 2453913), (10, 5860026), (19, 994593), (20, 1770387)]),
            (24, 32, 80, 1, [(2, 7977959), (6, 1792960), (10, 4107312), (18, 2659891), (19, 1069824), (20, 1857645)]),
            (25, 32, 80, 1, [(2, 14116711), (10, 3486300), (18, 2273546), (20, 547628)]),
            (52, 64, 80, 1, [(2, 14116711), (10, 3476896), (18, 2432404), (20, 586043)]),
            (106, 128, 80, 1, [(2, 13701425), (10, 3497774), (18, 2524369), (20, 608274)]),
            (107, 128, 80, 1, [(2, 13563265), (10, 3515500), (18, 2617031), (20, 630680)]),
            (108, 128, 80, 1, [(2, 14312601), (10, 3447676), (18, 2566976)]),
            (109, 128, 80, 1, [(2, 14142533), (10, 3471375), (18, 2662419)]),
            (110, 128, 80, 1, [(2, 13954744), (10, 3488929), (18, 2757294)]),
            (111, 128, 80, 1, [(2, 13748988), (10, 3549526), (18, 2872622)]),
            (112, 128, 80, 1, [(2, 13530614), (10, 3574872), (18, 2975245)]),
            (113, 128, 80, 1, [(2, 13306180), (10, 3592896), (18, 3078317)]),
            (57, 64, 80, 1, [(2, 13418918), (10, 3704183), (18, 3326477)]),
            (58, 64, 80, 1, [(2, 12868401), (10, 3760552), (18, 3560661)]),
            (59, 64, 80, 1, [(2, 12252592), (10, 3842829), (18, 3819794)]),
            (30, 32, 80, 1, [(2, 12206415), (10, 3992186), (18, 4370560)]),
            (31, 32, 80, 1, [(2, 10566841), (10, 3992184), (18, 4879064)]),
        ]),
        ('93/4', '191/8', [
            (0, 2, 24, 0, [(1, 1625972), (6, 326036), (7, 388488), (10, 2597116), (19, 434243)]),
            (2, 4, 24, 0, [(2, 8536381), (6, 1564685), (7, 2518847), (10, 5921632), (19, 1029351), (20, 1804696)]),
            (24, 32, 80, 1, [(2, 8217648), (6, 1855825), (10, 4212481), (18, 2729214), (19, 1107042), (20, 1892511)]),
            (25, 32, 80, 1, [(2, 14550345), (10, 3572809), (18, 2329241), (20, 552585)]),
            (52, 64, 80, 1, [(2, 14550345), (10, 3563559), (18, 2490942), (20, 591111)]),
            (106, 128, 80, 1, [(2, 14114039), (10, 3585245), (18, 2584633), (20, 613424)]),
            (107, 128, 80, 1, [(2, 13974108), (10, 3603472), (18, 2680533), (20, 636269)]),
            (108, 128, 80, 1, [(2, 14735509), (10, 3536818), (18, 2632747)]),
            (109, 128, 80, 1, [(2, 14555205), (10, 3560582), (18, 2729781)]),
            (110, 128, 80, 1, [(2, 14356582), (10, 3578690), (18, 2826464)]),
            (111, 128, 80, 1, [(2, 14144978), (10, 3641596), (18, 2944358)]),
            (56, 64, 80, 1, [(2, 14305547), (10, 3727646), (18, 3174429)]),
            (57, 64, 80, 1, [(2, 13799130), (10, 3800781), (18, 3410588)]),
            (58, 64, 80, 1, [(2, 13232673), (10, 3858257), (18, 3650883)]),
            (59, 64, 80, 1, [(2, 12604062), (10, 3943564), (18, 3919347)]),
            (30, 32, 80, 1, [(2, 12550779), (10, 4097279), (18, 4483188)]),
            (31, 32, 80, 1, [(2, 10862942), (10, 4097279), (18, 5007678)]),
        ]),
        ('191/8', '49/2', [
            (0, 2, 24, 0, [(1, 1671841), (6, 331255), (7, 397120), (10, 2622094), (19, 448590)]),
            (2, 4, 24, 0, [(2, 8781290), (6, 1616385), (7, 2581197), (10, 5981282), (19, 1068708), (20, 1835023)]),
            (12, 16, 48, 1, [(2, 15000095), (10, 3762774), (18, 2498198), (20, 612228)]),
            (52, 64, 80, 1, [(2, 15000095), (10, 3643456), (18, 2548140), (20, 577639)]),
            (106, 128, 80, 1, [(2, 14553475), (10, 3665242), (18, 2643259), (20, 599269)]),
            (107, 128, 80, 1, [(2, 14404407), (10, 3683958), (18, 2740780), (20, 621464)]),
            (108, 128, 80, 1, [(2, 15141318), (10, 3621790), (18, 2698771)]),
            (109, 128, 80, 1, [(2, 14958222), (10, 3645712), (18, 2799112)]),
            (110, 128, 80, 1, [(2, 14755895), (10, 3664283), (18, 2899314)]),
            (111, 128, 80, 1, [(2, 14539777), (10, 3728941), (18, 3021407)]),
            (56, 64, 80, 1, [(2, 14702605), (10, 3816466), (18, 3255867)]),
            (57, 64, 80, 1, [(2, 14182908), (10, 3891477), (18, 3498585)]),
            (58, 64, 80, 1, [(2, 13594268), (10, 3949824), (18, 3745260)]),
            (59, 64, 80, 1, [(2, 12941609), (10, 4037096), (18, 4019066)]),
            (30, 32, 80, 1, [(2, 12884876), (10, 4193608), (18, 4599874)]),
            (31, 32, 80, 1, [(2, 11147319), (10, 4193610), (18, 5136530)]),
        ]),
        ('49/2', '101/4', [
            (0, 2, 24, 0, [(1, 1727843), (6, 338035), (7, 407668), (10, 2650822), (19, 465342)]),
            (2, 4, 24, 0, [(2, 9085756), (6, 1680022), (7, 2656501), (10, 6050226), (19, 1113365), (20, 1870322)]),
            (24, 32, 80, 1, [(2, 8744512), (6, 1992960), (10, 4437798), (18, 2878310), (19, 1197065), (20, 1960290)]),
            (25, 32, 80, 1, [(2, 15541151), (10, 3749844), (18, 2444266), (20, 531333)]),
            (52, 64, 80, 1, [(2, 15541151), (10, 3739148), (18, 2614375), (20, 568460)]),
            (106, 128, 80, 1, [(2, 15069388), (10, 3760786), (18, 2712649), (20, 589905)]),
            (107, 128, 80, 1, [(2, 14917550), (10, 3780026), (18, 2813694), (20, 611948)]),
            (108, 128, 80, 1, [(2, 15639345), (10, 3721687), (18, 2778030)]),
            (109, 128, 80, 1, [(2, 15437063), (10, 3745549), (18, 2878640)]),
            (110, 128, 80, 1, [(2, 15235657), (10, 3764664), (18, 2982658)]),
            (111, 128, 80, 1, [(2, 15006831), (10, 3830984), (18, 3107456)]),
            (56, 64, 80, 1, [(2, 15180652), (10, 3920360), (18, 3350370)]),
            (57, 64, 80, 1, [(2, 14638119), (10, 3997347), (18, 3600256)]),
            (58, 64, 80, 1, [(2, 14030084), (10, 4056635), (18, 3853920)]),
            (59, 64, 80, 1, [(2, 13355392), (10, 4145998), (18, 4135648)]),
            (30, 32, 80, 1, [(2, 13296172), (10, 4305243), (18, 4732618)]),
            (31, 32, 80, 1, [(2, 11493126), (10, 4305243), (18, 5287219)]),
        ]),
        ('101/4', '26', [
            (0, 2, 24, 0, [(1, 1784497), (6, 345229), (7, 418397), (10, 2678552), (19, 482625)]),
            (2, 4, 24, 0, [(2, 9389914), (6, 1741806), (7, 2730943), (10, 6117334), (19, 1159063), (20, 1905935)]),
            (24, 32, 80, 1, [(2, 9033287), (6, 2068555), (10, 4559700), (18, 2959926), (19, 1246713), (20, 1998128)]),
            (25, 32, 80, 1, [(2, 16084875), (10, 3845260), (18, 2506784), (20, 521665)]),
            (52, 64, 80, 1, [(2, 16084875), (10, 3833681), (18, 2681328), (20, 558134)]),
            (106, 128, 80, 1, [(2, 15599661), (10, 3855165), (18, 2782820), (20, 579341)]),
            (107, 128, 80, 1, [(2, 15429780), (10, 3875022), (18, 2884118), (20, 600495)]),
            (108, 128, 80, 1, [(2, 16134157), (10, 3820607), (18, 2855229)]),
            (109, 128, 80, 1, [(2, 15927636), (10, 3844477), (18, 2959373)]),
            (110, 128, 80, 1, [(2, 15713963), (10, 3864173), (18, 3065597)]),
            (111, 128, 80, 1, [(2, 15485365), (10, 3932247), (18, 3194874)]),
            (56, 64, 80, 1, [(2, 15663290), (10, 4023334), (18, 3444551)]),
            (57, 64, 80, 1, [(2, 15097526), (10, 4102292), (18, 3701651)]),
            (58, 64, 80, 1, [(2, 14470003), (10, 4162495), (18, 3962345)]),
            (59, 64, 80, 1, [(2, 13773131), (10, 4253927), (18, 4252044)]),
            (30, 32, 80, 1, [(2, 13703484), (10, 4415841), (18, 4865270)]),
            (31, 32, 80, 1, [(2, 11837157), (10, 4415837), (18, 5435679)]),
        ]),
        ('26', '107/4', [
            (0, 2, 24, 0, [(1, 1840120), (6, 351684), (7, 428679), (10, 2705978), (19, 498709)]),
            (2, 4, 24, 0, [(2, 9692044), (6, 1803617), (7, 2803476), (10, 6182862), (19, 1201416), (20, 1938787)]),
            (24, 32, 80, 1, [(2, 9319626), (6, 2144498), (10, 4681231), (18, 3039856), (19, 1293007), (20, 2033415)]),
            (25, 32, 80, 1, [(2, 16610546), (10, 3942229), (18, 2567399), (20, 515220)]),
            (52, 64, 80, 1, [(2, 16610546), (10, 3929695), (18, 2747939), (20, 551597)]),
            (106, 128, 80, 1, [(2, 16104067), (10, 3951069), (18, 2851005), (20, 572347)]),
            (107, 128, 80, 1, [(2, 15936639), (10, 3971463), (18, 2955825), (20, 593471)]),
            (108, 128, 80, 1, [(2, 16420781), (10, 3948320), (18, 2966667), (20, 143982)]),
            (109, 128, 80, 1, [(2, 16422442), (10, 3942525), (18, 3036534)]),
            (55, 64, 80, 1, [(2, 16648755), (10, 4032499), (18, 3276618)]),
            (56, 64, 80, 1, [(2, 16136345), (10, 4125401), (18, 3532749)]),
            (57, 64, 80, 1, [(2, 15560783), (10, 4206202), (18, 3796638)]),
            (58, 64, 80, 1, [(2, 14907264), (10, 4267401), (18, 4064019)]),
            (59, 64, 80, 1, [(2, 14187213), (10, 4360873), (18, 4363358)]),
            (30, 32, 80, 1, [(2, 14122664), (10, 4525383), (18, 4992122)]),
            (31, 32, 80, 1, [(2, 12183979), (10, 4525385), (18, 5577672)]),
        ]),
        ('107/4', '55/2', [
            (0, 2, 24, 0, [(1, 1896357), (6, 358676), (7, 439121), (10, 2732500), (19, 516627)]),
            (2, 4, 24, 0, [(2, 9991293), (6, 1867876), (7, 2877738), (10, 6246781), (19, 1249936), (20, 1973660)]),
            (24, 32, 80, 1, [(2, 9604332), (6, 2220243), (10, 4802249), (18, 3118960), (19, 1345129), (20, 2068885)]),
            (25, 32, 80, 1, [(2, 17156846), (10, 4035523), (18, 2625753), (20, 502855)]),
            (52, 64, 80, 1, [(2, 17156846), (10, 4022102), (18, 2810541), (20, 538397)]),
            (106, 128, 80, 1, [(2, 16632926), (10, 4043349), (18, 2915038), (20, 558489)]),
            (107, 128, 80, 1, [(2, 16462761), (10, 4064256), (18, 3023285), (20, 579315)]),
            (108, 128, 80, 1, [(2, 16512400), (10, 4101905), (18, 3111510), (20, 432661)]),
            (109, 128, 80, 1, [(2, 16941053), (10, 4036868), (18, 3109267)]),
            (55, 64, 80, 1, [(2, 17173811), (10, 4129058), (18, 3355450)]),
            (56, 64, 80, 1, [(2, 16646756), (10, 4223565), (18, 3617746)]),
            (57, 64, 80, 1, [(2, 16046952), (10, 4306236), (18, 3888246)]),
            (58, 64, 80, 1, [(2, 15372832), (10, 4368266), (18, 4162037)]),
            (59, 64, 80, 1, [(2, 14623026), (10, 4463642), (18, 4466538)]),
            (30, 32, 80, 1, [(2, 14554207), (10, 4630654), (18, 5112286)]),
            (31, 32, 80, 1, [(2, 12548151), (10, 4630650), (18, 5712332)]),
        ]),
        ('55/2', '113/4', [
            (0, 2, 24, 0, [(1, 1951309), (6, 364893), (7, 449171), (10, 2758838), (19, 533275)]),
            (2, 4, 24, 0, [(2, 10213452), (6, 2565312), (7, 2960038), (10, 6320252), (19, 1309237), (20, 1457515)]),
            (24, 32, 80, 1, [(2, 9893672), (6, 2298754), (10, 4922795), (18, 3199331), (19, 1393976), (20, 2101341)]),
            (25, 32, 80, 1, [(2, 17696328), (10, 4130388), (18, 2687521), (20, 516161)]),
            (52, 64, 80, 1, [(2, 17696328), (10, 4116129), (18, 2875127), (20, 552582)]),
            (106, 128, 80, 1, [(2, 17155109), (10, 4137198), (18, 2982840), (20, 573483)]),
            (107, 128, 80, 1, [(2, 16974168), (10, 4158668), (18, 3092944), (20, 594847)]),
            (108, 128, 80, 1, [(2, 16779985), (10, 4231569), (18, 3227991), (20, 621020)]),
            (109, 128, 80, 1, [(2, 17467570), (10, 4128863), (18, 3179243)]),
            (55, 64, 80, 1, [(2, 17713312), (10, 4223198), (18, 3431360)]),
            (56, 64, 80, 1, [(2, 17164517), (10, 4319257), (18, 3699676)]),
            (57, 64, 80, 1, [(2, 16539397), (10, 4403757), (18, 3976624)]),
            (58, 64, 80, 1, [(2, 15843885), (10, 4466569), (18, 4256668)]),
            (59, 64, 80, 1, [(2, 15069604), (10, 4563857), (18, 4568296)]),
            (30, 32, 80, 1, [(2, 14991638), (10, 4733202), (18, 5226166)]),
            (31, 32, 80, 1, [(2, 12917296), (10, 4733201), (18, 5840291)]),
        ]),
        ('113/4', '233/8', [
            (0, 2, 24, 0, [(1, 2015045), (6, 372464), (7, 460848), (10, 2788892), (19, 553807)]),
            (2, 4, 24, 0, [(2, 10512330), (6, 3038223), (7, 3049468), (10, 6398244), (19, 1374457), (20, 1147647)]),
            (24, 32, 80, 1, [(2, 10227506), (6, 2384674), (10, 5062930), (18, 3291346), (19, 1454564), (20, 2141965)]),
            (25, 32, 80, 1, [(2, 18334473), (10, 4238550), (18, 2756472), (20, 520517)]),
            (52, 64, 80, 1, [(2, 18334473), (10, 4223257), (18, 2948967), (20, 557257)]),
            (106, 128, 80, 1, [(2, 17771986), (10, 4244094), (18, 3060181), (20, 578461)]),
            (107, 128, 80, 1, [(2, 17587324), (10, 4266169), (18, 3174199), (20, 600219)]),
            (108, 128, 80, 1, [(2, 17386113), (10, 4341017), (18, 3311988), (20, 626465)]),
            (109, 128, 80, 1, [(2, 18066710), (10, 4237651), (18, 3264295)]),
            (55, 64, 80, 1, [(2, 18321619), (10, 4334550), (18, 3525336)]),
            (56, 64, 80, 1, [(2, 17754946), (10, 4432405), (18, 3800827)]),
            (57, 64, 80, 1, [(2, 17108802), (10, 4519086), (18, 4085495)]),
            (58, 64, 80, 1, [(2, 16381457), (10, 4582824), (18, 4372977)]),
            (59, 64, 80, 1, [(2, 15579511), (10, 4682363), (18, 4693098)]),
            (30, 32, 80, 1, [(2, 15495191), (10, 4854474), (18, 5370570)]),
            (31, 32, 80, 1, [(2, 13341574), (10, 4854479), (18, 6001642)]),
        ]),
        ('233/8', '30', [
            (0, 2, 24, 0, [(1, 2079593), (6, 380371), (7, 472620), (10, 2817869), (19, 573491)]),
            (2, 4, 24, 0, [(2, 10857795), (6, 3131879), (7, 3134475), (10, 6467815), (19, 1428110), (20, 1167375)]),
            (24, 32, 80, 1, [(2, 10558447), (6, 2476444), (10, 5202547), (18, 3383837), (19, 1512179), (20, 2179407)]),
            (25, 32, 80, 1, [(2, 18954180), (10, 4348091), (18, 2826757), (20, 537059)]),
            (52, 64, 80, 1, [(2, 18954180), (10, 4331759), (18, 3024185), (20, 574971)]),
            (106, 128, 80, 1, [(2, 18376042), (10, 4352434), (18, 3137180), (20, 596661)]),
            (107, 128, 80, 1, [(2, 18179295), (10, 4375174), (18, 3253312), (20, 618950)]),
            (108, 128, 80, 1, [(2, 18915671), (10, 4321672), (18, 3229139)]),
            (109, 128, 80, 1, [(2, 18674572), (10, 4345232), (18, 3347207)]),
            (55, 64, 80, 1, [(2, 18934927), (10, 4444609), (18, 3613162)]),
            (56, 64, 80, 1, [(2, 18343835), (10, 4544355), (18, 3895486)]),
            (57, 64, 80, 1, [(2, 17669397), (10, 4633084), (18, 4187388)]),
            (58, 64, 80, 1, [(2, 16925125), (10, 4697802), (18, 4484104)]),
            (59, 64, 80, 1, [(2, 16095229), (10, 4799585), (18, 4812349)]),
            (30, 32, 80, 1, [(2, 16007206), (10, 4974404), (18, 5506268)]),
            (31, 32, 80, 1, [(2, 13770396), (10, 4974400), (18, 6155987)]),
        ]),
        ('30', '247/8', [
            (0, 2, 24, 0, [(1, 2142661), (6, 387706), (7, 484010), (10, 2846565), (19, 593364)]),
            (2, 4, 24, 0, [(2, 11209584), (6, 3221434), (7, 3218551), (10, 6535664), (19, 1483108), (20, 1189295)]),
            (12, 16, 48, 1, [(2, 19590398), (10, 4603873), (18, 3041672), (20, 716872)]),
            (52, 64, 80, 1, [(2, 19590398), (10, 4439113), (18, 3096660), (20, 586723)]),
            (106, 128, 80, 1, [(2, 18987107), (10, 4459546), (18, 3213185), (20, 609023)]),
            (107, 128, 80, 1, [(2, 18786929), (10, 4482898), (18, 3333249), (20, 631978)]),
            (108, 128, 80, 1, [(2, 19527919), (10, 4429243), (18, 3308905)]),
            (109, 128, 80, 1, [(2, 19272416), (10, 4452718), (18, 3428842)]),
            (55, 64, 80, 1, [(2, 19549081), (10, 4554652), (18, 3703586)]),
            (56, 64, 80, 1, [(2, 18940186), (10, 4656134), (18, 3992883)]),
            (57, 64, 80, 1, [(2, 18244632), (10, 4747034), (18, 4292317)]),
            (58, 64, 80, 1, [(2, 17460462), (10, 4812644), (18, 4594112)]),
            (59, 64, 80, 1, [(2, 16601572), (10, 4916665), (18, 4932835)]),
            (30, 32, 80, 1, [(2, 16509141), (10, 5094144), (18, 5643510)]),
            (31, 32, 80, 1, [(2, 14192590), (10, 5094147), (18, 6309691)]),
        ]),
        ('247/8', '127/4', [
            (0, 2, 24, 0, [(1, 2206599), (6, 395297), (7, 495553), (10, 2874265), (19, 613766)]),
            (2, 4, 24, 0, [(2, 11564291), (6, 3317303), (7, 3300978), (10, 6601214), (19, 1538508), (20, 1200167)]),
            (12, 16, 48, 1, [(2, 20228063), (10, 4716175), (18, 3113973), (20, 700243)]),
            (52, 64, 80, 1, [(2, 20228063), (10, 4545202), (18, 3169860), (20, 601139)]),
            (106, 128, 80, 1, [(2, 19598613), (10, 4565445), (18, 3288125), (20, 623791)]),
            (107, 128, 80, 1, [(2, 19385832), (10, 4589450), (18, 3410266), (20, 647164)]),
            (54, 64, 80, 1, [(2, 20724459), (10, 4612739), (18, 3532997)]),
            (55, 64, 80, 1, [(2, 20171494), (10, 4663213), (18, 3792723)]),
            (56, 64, 80, 1, [(2, 19528283), (10, 4766414), (18, 4086909)]),
            (57, 64, 80, 1, [(2, 18819890), (10, 4859446), (18, 4395890)]),
            (58, 64, 80, 1, [(2, 18010639), (10, 4925891), (18, 4704900)]),
            (59, 64, 80, 1, [(2, 17123540), (10, 5032134), (18, 5051907)]),
            (30, 32, 80, 1, [(2, 17017832), (10, 5212222), (18, 5779319)]),
            (31, 32, 80, 1, [(2, 14620273), (10, 5212216), (18, 6461933)]),
        ]),
        ('127/4', '261/8', [
            (0, 2, 24, 0, [(1, 2271429), (6, 402532), (7, 507160), (10, 2901009), (19, 634706)]),
            (2, 4, 24, 0, [(2, 11916040), (6, 3412549), (7, 3380982), (10, 6665233), (19, 1595240), (20, 1204959)]),
            (12, 16, 48, 1, [(2, 20866250), (10, 4827262), (18, 3182349), (20, 671584)]),
            (52, 64, 80, 1, [(2, 20866250), (10, 4650105), (18, 3239090), (20, 598209)]),
            (53, 64, 80, 1, [(2, 20809854), (10, 4752349), (18, 3507487), (20, 648199)]),
            (54, 64, 80, 1, [(2, 21339656), (10, 4722623), (18, 3616081)]),
            (55, 64, 80, 1, [(2, 20763188), (10, 4774273), (18, 3880217)]),
            (56, 64, 80, 1, [(2, 20104152), (10, 4879359), (18, 4183428)]),
            (57, 64, 80, 1, [(2, 19366833), (10, 4974500), (18, 4497759)]),
            (58, 64, 80, 1, [(2, 18533200), (10, 5041919), (18, 4816258)]),
            (59, 64, 80, 1, [(2, 17611010), (10, 5150375), (18, 5169229)]),
            (30, 32, 80, 1, [(2, 17508439), (10, 5333228), (18, 5915850)]),
            (31, 32, 80, 1, [(2, 15032069), (10, 5333230), (18, 6615019)]),
        ]),
        ('261/8', '33', [
            (0, 2, 24, 0, [(1, 2297452), (6, 404773), (7, 511688), (10, 2912835), (19, 643025)]),
            (2, 4, 24, 0, [(2, 12066489), (6, 3453771), (7, 3417383), (10, 6692217), (19, 1618836), (20, 1209273)]),
            (12, 16, 48, 1, [(2, 21135559), (10, 4875391), (18, 3212662), (20, 663024)]),
            (26, 32, 80, 1, [(2, 21135559), (10, 4866935), (18, 3567782), (20, 650072)]),
            (54, 64, 80, 1, [(2, 21600639), (10, 4770433), (18, 3652722)]),
            (55, 64, 80, 1, [(2, 21012232), (10, 4822673), (18, 3920920)]),
            (56, 64, 80, 1, [(2, 20345144), (10, 4928499), (18, 4226397)]),
            (57, 64, 80, 1, [(2, 19599437), (10, 5024641), (18, 4545414)]),
            (29, 32, 80, 1, [(2, 19809612), (10, 5256227), (18, 5253109)]),
            (30, 32, 80, 1, [(2, 17714677), (10, 5385881), (18, 5976518)]),
            (31, 32, 80, 1, [(2, 15204990), (10, 5385886), (18, 6683541)]),
        ]),
        ('33', '34', [
            (0, 2, 24, 0, [(1, 2369726), (6, 411946), (7, 524516), (10, 2942861), (19, 666645)]),
            (2, 4, 24, 0, [(2, 12470638), (6, 3566079), (7, 3510104), (10, 6762938), (19, 1684023), (20, 1209319)]),
            (12, 16, 48, 1, [(2, 21869795), (10, 5001581), (18, 3294495), (20, 623821)]),
            (52, 64, 80, 1, [(2, 21869795), (10, 4814731), (18, 3351694), (20, 562959)]),
            (53, 64, 80, 1, [(2, 21808107), (10, 4919685), (18, 3628681), (20, 609858)]),
            (54, 64, 80, 1, [(2, 22251865), (10, 4901302), (18, 3757501)]),
            (55, 64, 80, 1, [(2, 21648161), (10, 4955025), (18, 4033688)]),
            (56, 64, 80, 1, [(2, 20963895), (10, 5063027), (18, 4350032)]),
            (57, 64, 80, 1, [(2, 20187270), (10, 5161741), (18, 4676245)]),
            (58, 64, 80, 1, [(2, 19309214), (10, 5230651), (18, 5006184)]),
            (59, 64, 80, 1, [(2, 18353086), (10, 5342871), (18, 5377086)]),
            (30, 32, 80, 1, [(2, 18242192), (10, 5530122), (18, 6150394)]),
            (31, 32, 80, 1, [(2, 15643865), (10, 5530123), (18, 6880861)]),
        ]),
        ('34', '35', [
            (0, 2, 24, 0, [(1, 2443009), (6, 419490), (7, 537430), (10, 2971786), (19, 690936)]),
            (2, 4, 24, 0, [(2, 12872883), (6, 3670400), (7, 3603737), (10, 6831680), (19, 1751403), (20, 1220620)]),
            (12, 16, 48, 1, [(2, 22607178), (10, 5126330), (18, 3370385), (20, 589707)]),
            (52, 64, 80, 1, [(2, 22607178), (10, 4932469), (18, 3428401), (20, 526214)]),
            (53, 64, 80, 1, [(2, 22554114), (10, 5039283), (18, 3713795), (20, 570390)]),
            (54, 64, 80, 1, [(2, 22917941), (10, 5031163), (18, 3860218)]),
            (55, 64, 80, 1, [(2, 22298682), (10, 5086542), (18, 4144256)]),
            (56, 64, 80, 1, [(2, 21577886), (10, 5196585), (18, 4466864)]),
            (57, 64, 80, 1, [(2, 20779518), (10, 5297948), (18, 4804400)]),
            (58, 64, 80, 1, [(2, 19874969), (10, 5367855), (18, 5143098)]),
            (59, 64, 80, 1, [(2, 18871649), (10, 5482738), (18, 5521623)]),
            (30, 32, 80, 1, [(2, 18763166), (10, 5673266), (18, 6317771)]),
            (31, 32, 80, 1, [(2, 16079572), (10, 5673268), (18, 7068225)]),
        ]),
        ('35', '36', [
            (0, 2, 24, 0, [(1, 2514604), (6, 426284), (7, 550014), (10, 3000462), (19, 715472)]),
            (2, 4, 24, 0, [(2, 13280117), (6, 3788486), (7, 3697794), (10, 6898975), (19, 1820920), (20, 1215968)]),
            (12, 16, 48, 1, [(2, 23364058), (10, 5249602), (18, 3447912), (20, 536494)]),
            (26, 32, 80, 1, [(2, 23364058), (10, 5233678), (18, 3828632), (20, 513544)]),
            (54, 64, 80, 1, [(2, 23548920), (10, 5163995), (18, 3969355)]),
            (55, 64, 80, 1, [(2, 22907365), (10, 5220881), (18, 4261864)]),
            (56, 64, 80, 1, [(2, 22178356), (10, 5333130), (18, 4595966)]),
            (57, 64, 80, 1, [(2, 21340443), (10, 5437129), (18, 4941217)]),
            (29, 32, 80, 1, [(2, 21573031), (10, 5685795), (18, 5713526)]),
            (30, 32, 80, 1, [(2, 19263919), (10, 5819691), (18, 6500387)]),
            (31, 32, 80, 1, [(2, 16497647), (10, 5819695), (18, 7272933)]),
        ]),
        ('36', '297/8', [
            (0, 2, 24, 0, [(1, 2596141), (6, 434346), (7, 564241), (10, 3031550), (19, 741474)]),
            (2, 4, 24, 0, [(2, 13724271), (6, 3904249), (7, 3799688), (10, 6973726), (19, 1893667), (20, 1225515)]),
            (12, 16, 48, 1, [(2, 24176649), (10, 5391090), (18, 3536943), (20, 499243)]),
            (26, 32, 80, 1, [(2, 24176649), (10, 5372469), (18, 3927019), (20, 469698)]),
            (54, 64, 80, 1, [(2, 24275613), (10, 5311094), (18, 4086288)]),
            (55, 64, 80, 1, [(2, 23608634), (10, 5369783), (18, 4387637)]),
            (56, 64, 80, 1, [(2, 22850145), (10, 5484371), (18, 4731304)]),
            (57, 64, 80, 1, [(2, 21996647), (10, 5591461), (18, 5089268)]),
            (29, 32, 80, 1, [(2, 22228191), (10, 5846371), (18, 5881589)]),
            (30, 32, 80, 1, [(2, 19842342), (10, 5981813), (18, 6693089)]),
            (31, 32, 80, 1, [(2, 16970940), (10, 5981818), (18, 7488279)]),
        ]),
        ('297/8', '153/4', [
            (0, 2, 24, 0, [(1, 2675784), (6, 441857), (7, 578063), (10, 3062295), (19, 769595)]),
            (2, 4, 24, 0, [(2, 14166245), (6, 4021510), (7, 3904048), (10, 7046376), (19, 1975349), (20, 1237062)]),
            (12, 16, 48, 1, [(2, 25019821), (10, 5527529), (18, 3618984), (20, 443983)]),
            (26, 32, 80, 1, [(2, 25019821), (10, 5506178), (18, 4020078), (20, 406144)]),
            (54, 64, 80, 1, [(2, 25000583), (10, 5457029), (18, 4202901)]),
            (55, 64, 80, 1, [(2, 24316181), (10, 5517557), (18, 4513165)]),
            (56, 64, 80, 1, [(2, 23536895), (10, 5634438), (18, 4866424)]),
            (57, 64, 80, 1, [(2, 22649571), (10, 5744494), (18, 5234810)]),
            (29, 32, 80, 1, [(2, 22888395), (10, 6005654), (18, 6052334)]),
            (30, 32, 80, 1, [(2, 20406664), (10, 6142642), (18, 6883225)]),
            (31, 32, 80, 1, [(2, 17454649), (10, 6142640), (18, 7707160)]),
        ]),
        ('153/4', '315/8', [
            (0, 2, 24, 0, [(1, 2756485), (6, 449652), (7, 591972), (10, 3091905), (19, 796681)]),
            (2, 4, 24, 0, [(2, 14615040), (6, 4143652), (7, 4006134), (10, 7117293), (19, 2052852), (20, 1241485)]),
            (12, 16, 48, 1, [(2, 25858682), (10, 5665657), (18, 3702402), (20, 392361)]),
            (26, 32, 80, 1, [(2, 25858682), (10, 5641435), (18, 4110227), (20, 346202)]),
            (54, 64, 80, 1, [(2, 25704015), (10, 5603981), (18, 4315604)]),
            (55, 64, 80, 1, [(2, 25005427), (10, 5666327), (18, 4636843)]),
            (56, 64, 80, 1, [(2, 24185746), (10, 5785522), (18, 4997200)]),
            (57, 64, 80, 1, [(2, 23283903), (10, 5898584), (18, 5378238)]),
            (29, 32, 80, 1, [(2, 23530557), (10, 6166032), (18, 6218046)]),
            (30, 32, 80, 1, [(2, 20982536), (10, 6304570), (18, 7073547)]),
            (31, 32, 80, 1, [(2, 17917734), (10, 6304567), (18, 7917020)]),
        ]),
        ('315/8', '81/2', [
            (0, 2, 24, 0, [(1, 2835346), (6, 456747), (7, 605516), (10, 3121257), (19, 823991)]),
            (2, 4, 24, 0, [(2, 15050479), (6, 4260762), (7, 4108331), (10, 7186395), (19, 2132178), (20, 1248074)]),
            (12, 16, 48, 1, [(2, 26680857), (10, 5802158), (18, 3787671), (20, 337920)]),
            (26, 32, 80, 1, [(2, 26680857), (10, 5775268), (18, 4204953), (20, 283345)]),
            (54, 64, 80, 1, [(2, 26423102), (10, 5749866), (18, 4434015)]),
            (55, 64, 80, 1, [(2, 25698897), (10, 5814082), (18, 4764538)]),
            (56, 64, 80, 1, [(2, 24858266), (10, 5935515), (18, 5134778)]),
            (57, 64, 80, 1, [(2, 23922239), (10, 6051605), (18, 5526669)]),
            (29, 32, 80, 1, [(2, 24165993), (10, 6325280), (18, 6389875)]),
            (30, 32, 80, 1, [(2, 21542200), (10, 6465337), (18, 7268300)]),
            (31, 32, 80, 1, [(2, 18390263), (10, 6465336), (18, 8138617)]),
        ]),
        ('81/2', '167/4', [
            (0, 2, 24, 0, [(1, 2924551), (6, 465202), (7, 620803), (10, 3152519), (19, 854912)]),
            (2, 4, 24, 0, [(2, 15541839), (6, 4398581), (7, 4218444), (10, 7261331), (19, 2221099), (20, 1243810)]),
            (12, 16, 48, 1, [(2, 27612045), (10, 5952750), (18, 3878735), (20, 265218)]),
            (26, 32, 80, 1, [(2, 27612045), (10, 5922977), (18, 4305621), (20, 199987)]),
            (54, 64, 80, 1, [(2, 27203018), (10, 5913664), (18, 4564040)]),
            (55, 64, 80, 1, [(2, 26451222), (10, 5979985), (18, 4904493)]),
            (56, 64, 80, 1, [(2, 25578105), (10, 6103940), (18, 5285296)]),
            (57, 64, 80, 1, [(2, 24615363), (10, 6223422), (18, 5688772)]),
            (29, 32, 80, 1, [(2, 24877507), (10, 6504098), (18, 6579818)]),
            (30, 32, 80, 1, [(2, 22160193), (10, 6645903), (18, 7482819)]),
            (31, 32, 80, 1, [(2, 18914285), (10, 6645893), (18, 8381694)]),
        ]),
        ('167/4', '43', [
            (0, 2, 24, 0, [(1, 3011920), (6, 473066), (7, 635629), (10, 3183416), (19, 884201)]),
            (2, 4, 24, 0, [(2, 16042504), (6, 4527079), (7, 4331108), (10, 7334115), (19, 2305782), (20, 1252745)]),
            (12, 16, 48, 1, [(2, 18212955), (3, 10056721), (10, 5961245), (18, 3810358), (20, 787007)]),
            (26, 32, 80, 1, [(2, 28539476), (10, 6072310), (18, 4407214), (20, 141640)]),
            (27, 32, 80, 0, [(2, 28764065), (10, 6759965), (18, 5099871)]),
            (28, 32, 80, 0, [(2, 27878624), (10, 6969340), (18, 5889310)]),
            (29, 32, 80, 1, [(2, 25588794), (10, 6679274), (18, 6762842)]),
            (30, 32, 80, 1, [(2, 22784110), (10, 6822727), (18, 7692950)]),
            (31, 32, 80, 1, [(2, 19433009), (10, 6822728), (18, 8616903)]),
        ]),
        ('43', '177/4', [
            (0, 2, 24, 0, [(1, 3097147), (6, 480167), (7, 649968), (10, 3214042), (19, 915749)]),
            (2, 4, 24, 0, [(2, 16528020), (6, 4661319), (7, 4442681), (10, 7405110), (19, 2400024), (20, 1253200)]),
            (12, 16, 48, 1, [(2, 17735954), (3, 11426558), (10, 6088552), (18, 3876925), (20, 785365)]),
            (26, 32, 80, 1, [(2, 29479276), (10, 6216303), (18, 4505130), (20, 78466)]),
            (27, 32, 80, 0, [(2, 29610440), (10, 6803035), (18, 5231423)]),
            (28, 32, 80, 0, [(2, 28693177), (10, 7013037), (18, 6041445)]),
            (29, 32, 80, 1, [(2, 26335089), (10, 6848456), (18, 6937551)]),
            (30, 32, 80, 1, [(2, 23438905), (10, 6993465), (18, 7893945)]),
            (31, 32, 80, 1, [(2, 19977657), (10, 6993457), (18, 8842058)]),
        ]),
        ('177/4', '45', [
            (0, 2, 24, 0, [(1, 3150064), (6, 484998), (7, 658976), (10, 3231548), (19, 934898)]),
            (2, 4, 24, 0, [(2, 16825678), (6, 4737673), (7, 4507592), (10, 7446906), (19, 2455858), (20, 1252827)]),
            (12, 16, 48, 1, [(2, 17493130), (3, 12214653), (10, 6165369), (18, 3919250), (20, 781884)]),
            (13, 16, 48, 0, [(2, 30276351), (10, 7076175), (18, 5565823)]),
            (28, 32, 80, 1, [(2, 29183097), (10, 6742960), (18, 6133820)]),
            (29, 32, 80, 1, [(2, 26784192), (10, 6949627), (18, 7046301)]),
            (30, 32, 80, 1, [(2, 23835776), (10, 7095561), (18, 8016622)]),
            (31, 32, 80, 1, [(2, 20296436), (10, 7095556), (18, 8979111)]),
        ]),
        ('45', '371/8', [
            (0, 2, 24, 0, [(1, 3243169), (6, 495051), (7, 675530), (10, 3263550), (19, 969673)]),
            (2, 4, 24, 0, [(2, 17347358), (6, 4869449), (7, 4627204), (10, 7523871), (19, 2557659), (20, 1269680)]),
            (12, 16, 48, 1, [(2, 17249499), (3, 13434015), (10, 6311058), (18, 3994372), (20, 775523)]),
            (26, 32, 80, 1, [(2, 17249499), (3, 13434015), (10, 6271695), (18, 4435445), (20, 801093)]),
            (27, 32, 80, 0, [(2, 30926567), (3, 145023), (10, 6869677), (18, 5446833)]),
            (28, 32, 80, 0, [(2, 29965240), (3, 143419), (10, 7080614), (18, 6292661)]),
            (29, 32, 80, 1, [(2, 27478433), (3, 133500), (10, 7131239), (18, 7228158)]),
            (30, 32, 80, 1, [(2, 24447072), (3, 121095), (10, 7278832), (18, 8221992)]),
            (31, 32, 80, 1, [(2, 20797972), (3, 106339), (10, 7278837), (18, 9212212)]),
        ]),
        ('371/8', '191/4', [
            (0, 2, 24, 0, [(1, 3333323), (6, 504686), (7, 691764), (10, 3295342), (19, 1004983)]),
            (2, 4, 24, 0, [(2, 17860892), (6, 5000729), (7, 4751618), (10, 7599292), (19, 2663705), (20, 1292992)]),
            (12, 16, 48, 1, [(2, 14163152), (3, 17415925), (6, 107290), (10, 6415191), (18, 4030190), (20, 834780)]),
            (13, 16, 48, 0, [(2, 32134659), (10, 7171984), (18, 5869464)]),
            (28, 32, 80, 0, [(2, 29879251), (3, 1207313), (10, 7095014), (18, 6414806)]),
            (29, 32, 80, 1, [(2, 27387500), (3, 1122236), (10, 7285286), (18, 7368474)]),
            (30, 32, 80, 1, [(2, 24355539), (3, 1019049), (10, 7433958), (18, 8383979)]),
            (31, 32, 80, 1, [(2, 20705192), (3, 895355), (10, 7433949), (18, 9393666)]),
        ]),
        ('191/4', '393/8', [
            (0, 2, 24, 0, [(1, 3421049), (6, 513519), (7, 707294), (10, 3326731), (19, 1040631)]),
            (2, 4, 24, 0, [(2, 18369665), (6, 5138130), (7, 4873301), (10, 7672893), (19, 2772525), (20, 1307284)]),
            (6, 8, 48, 0, [(3, 35532754), (10, 6445038), (18, 4656046)]),
            (28, 32, 80, 0, [(2, 29783697), (3, 2279431), (10, 7106718), (18, 6529100)]),
            (29, 32, 80, 0, [(2, 27309059), (3, 2119423), (10, 7322073), (18, 7502924)]),
            (15, 16, 48, 0, [(2, 28512119), (3, 679918), (10, 7494601), (18, 9917708)]),
        ]),
        ('393/8', '405/8', [
            (0, 2, 24, 0, [(1, 3519734), (6, 524211), (7, 724858), (10, 3359476), (19, 1078491)]),
            (2, 4, 24, 0, [(2, 18942242), (6, 5286180), (7, 5004233), (10, 7750888), (19, 2885031), (20, 1323140)]),
            (6, 8, 48, 0, [(3, 36607418), (10, 6467603), (18, 4771691)]),
            (28, 32, 80, 0, [(2, 29838668), (3, 3276048), (10, 7124194), (18, 6655848)]),
            (29, 32, 80, 0, [(2, 27360331), (3, 3045195), (10, 7339313), (18, 7651355)]),
            (15, 16, 48, 0, [(2, 28593496), (3, 1575476), (10, 7510615), (18, 10115694)]),
        ]),
        ('405/8', '417/8', [
            (0, 2, 24, 0, [(1, 3616117), (6, 534193), (7, 741843), (10, 3391541), (19, 1118995)]),
            (2, 4, 24, 0, [(2, 19500355), (6, 5420500), (7, 5131142), (10, 7826724), (19, 3007709), (20, 1342075)]),
            (6, 8, 48, 0, [(3, 37641890), (10, 6490148), (18, 4899024)]),
            (28, 32, 80, 0, [(2, 29421375), (3, 4783493), (10, 7126724), (18, 6771017)]),
            (29, 32, 80, 0, [(2, 26954663), (3, 4443573), (10, 7341198), (18, 7780363)]),
            (15, 16, 48, 0, [(2, 28214408), (3, 2953309), (10, 7511012), (18, 10289508)]),
        ]),
        ('417/8', '215/4', [
            (0, 2, 24, 0, [(1, 3720247), (6, 544880), (7, 760081), (10, 3425399), (19, 1161290)]),
            (2, 4, 24, 0, [(2, 20107814), (6, 5585142), (7, 5272451), (10, 7906751), (19, 3136314), (20, 1351773)]),
            (6, 8, 48, 0, [(3, 38784257), (10, 6510853), (18, 5025389)]),
            (28, 32, 80, 0, [(2, 29315459), (3, 6051039), (10, 7136926), (18, 6902867)]),
            (29, 32, 80, 0, [(2, 26844049), (3, 5619537), (10, 7350975), (18, 7934480)]),
            (15, 16, 48, 0, [(2, 28133286), (3, 4114836), (10, 7519324), (18, 10494181)]),
        ]),
        ('215/4', '443/8', [
            (0, 2, 24, 0, [(1, 3825782), (6, 556015), (7, 778723), (10, 3458270), (19, 1204736)]),
            (2, 4, 24, 0, [(2, 20712214), (6, 5735198), (7, 5408272), (10, 7984709), (19, 3267373), (20, 1366042)]),
            (6, 8, 48, 0, [(3, 39911353), (10, 6531404), (18, 5154767)]),
            (28, 32, 80, 0, [(2, 28954333), (3, 7557564), (10, 7140617), (18, 7024378)]),
            (29, 32, 80, 0, [(2, 26511420), (3, 7017947), (10, 7354119), (18, 8077230)]),
            (15, 16, 48, 0, [(2, 27870869), (3, 5463487), (10, 7521636), (18, 10686425)]),
        ]),
        ('443/8', '57', [
            (0, 2, 24, 0, [(1, 3928622), (6, 566469), (7, 796643), (10, 3490494), (19, 1246212)]),
            (2, 4, 24, 0, [(2, 21326303), (6, 5886824), (7, 5547192), (10, 8060597), (19, 3393445), (20, 1383303)]),
            (6, 8, 48, 0, [(3, 41044675), (10, 6552486), (18, 5287869)]),
            (28, 32, 80, 0, [(2, 28759686), (3, 8893167), (10, 7148816), (18, 7159057)]),
            (29, 32, 80, 0, [(2, 26322150), (3, 8253616), (10, 7361971), (18, 8231988)]),
            (15, 16, 48, 0, [(2, 27683400), (3, 6698370), (10, 7528002), (18, 10893052)]),
        ]),
        ('57', '235/4', [
            (0, 2, 24, 0, [(1, 4033892), (6, 579435), (7, 816315), (10, 3525127), (19, 1293230)]),
            (2, 4, 24, 0, [(2, 21963826), (6, 6053080), (7, 5692385), (10, 8140329), (19, 3533137), (20, 1393213)]),
            (6, 8, 48, 0, [(3, 42239243), (10, 6571064), (18, 5424569)]),
            (14, 16, 48, 0, [(3, 42239243), (10, 6571064), (18, 6987137)]),
            (15, 16, 48, 0, [(2, 27500062), (3, 8029654), (10, 7531646), (18, 11099953)]),
        ]),
        ('235/4', '60', [
            (0, 2, 24, 0, [(1, 4111570), (6, 586465), (7, 829280), (10, 3548732), (19, 1327614)]),
            (2, 4, 24, 0, [(2, 22434754), (6, 6164310), (7, 5799492), (10, 8195875), (19, 3642747), (20, 1412012)]),
            (6, 8, 48, 0, [(3, 43092312), (10, 6587755), (18, 5528897)]),
            (14, 16, 48, 0, [(3, 43092312), (10, 6587755), (18, 7125496)]),
            (15, 16, 48, 0, [(2, 26842395), (3, 9538149), (10, 7519803), (18, 11222370)]),
        ]),
        ('60', '65', [
            (0, 2, 24, 0, [(1, 4428391), (6, 616229), (7, 882737), (10, 3638632), (19, 1460971)]),
            (2, 4, 24, 0, [(2, 24274642), (6, 6634106), (7, 6211017), (10, 8408675), (19, 4059828), (20, 1438069)]),
            (12, 16, 48, 0, [(3, 43471724), (6, 365326), (10, 6394197), (18, 4730412), (20, 1202063)]),
            (13, 16, 48, 0, [(3, 46513710), (10, 6399682), (18, 5806936)]),
            (28, 32, 48, 0, [(2, 28267175), (3, 15087429), (10, 7158801), (18, 8008531)]),
            (29, 32, 48, 0, [(2, 25835731), (3, 13984401), (10, 7370002), (18, 9208335)]),
            (15, 16, 48, 0, [(2, 25567651), (3, 14090120), (10, 7503321), (18, 11760916)]),
        ]),
        ('65', '70', [
            (0, 2, 24, 0, [(1, 4705475), (6, 653784), (7, 936367), (10, 3727569), (19, 1601619)]),
            (2, 4, 24, 0, [(2, 25976869), (6, 7032793), (7, 6626996), (10, 8619184), (19, 4506862), (20, 1568150)]),
            (6, 8, 48, 0, [(3, 49846888), (10, 6680082), (18, 6316074)]),
            (28, 32, 48, 0, [(2, 26222125), (3, 20627850), (10, 7128793), (18, 8345606)]),
            (29, 32, 48, 0, [(2, 23952753), (3, 19109616), (10, 7338177), (18, 9602797)]),
            (15, 16, 48, 0, [(2, 23688978), (3, 19244533), (10, 7468436), (18, 12273108)]),
        ]),
        ('70', '1213/16', [
            (0, 2, 24, 0, [(1, 5059653), (6, 681239), (7, 994833), (10, 3819492), (19, 1760456)]),
            (2, 4, 24, 0, [(2, 28060550), (6, 7944174), (7, 7088862), (10, 8836674), (19, 5022015), (20, 1200293)]),
            (6, 8, 48, 0, [(3, 53147790), (10, 6803473), (18, 6887294)]),
            (14, 16, 48, 0, [(3, 53147790), (10, 6803473), (18, 8901013)]),
            (15, 16, 48, 0, [(2, 16299952), (3, 30506768), (10, 7334136), (18, 12620220)]),
        ]),
        ('1213/16', '653/8', [
            (0, 2, 24, 0, [(1, 5415127), (6, 704442), (7, 1051877), (10, 3904815), (19, 1919581)]),
            (2, 4, 24, 0, [(2, 30298458), (6, 6348003), (7, 7524192), (10, 9021925), (19, 5511455), (20, 3161141)]),
            (6, 8, 48, 0, [(3, 57211113), (10, 6800415), (18, 7281161)]),
            (14, 16, 48, 0, [(3, 57211113), (10, 6800415), (18, 9421162)]),
            (15, 16, 48, 0, [(3, 52321052), (10, 6800428), (18, 11950171)]),
        ]),
        ('653/8', '761/8', [
            (0, 2, 24, 0, [(1, 6147123), (6, 778762), (7, 1182924), (10, 4093835), (19, 2310101)]),
            (2, 4, 24, 0, [(2, 34865976), (6, 7081835), (7, 8554885), (10, 9462866), (19, 6811648), (20, 3449125)]),
            (6, 8, 48, 0, [(3, 58968758), (4, 6206351), (10, 6834079), (18, 8260226)]),
            (28, 32, 48, 0, [(3, 63111627), (10, 6756750), (18, 9640329), (19, 249489)]),
            (29, 32, 48, 0, [(3, 58291870), (10, 6954862), (18, 11111822), (19, 253280)]),
            (15, 16, 48, 0, [(3, 58602173), (10, 7076442), (18, 14253945), (19, 255610)]),
        ]),
        ('761/8', '887/8', [
            (0, 2, 24, 0, [(1, 6947674), (6, 858086), (7, 1329870), (10, 4290635), (19, 2772835)]),
            (2, 4, 24, 0, [(2, 39954054), (6, 7771586), (7, 9721402), (10, 9921639), (19, 8400874), (20, 3965527)]),
            (6, 8, 48, 0, [(3, 37571997), (4, 38860830), (10, 6018956), (18, 8021978)]),
            (14, 16, 48, 0, [(3, 37571997), (4, 38860830), (10, 6018956), (18, 10422246)]),
            (15, 16, 48, 0, [(3, 64729411), (10, 7493680), (18, 17298618), (19, 1655165)]),
        ]),
        ('887/8', '517/4', [
            (0, 1, 24, 0, [(4, 90412020), (10, 4562114), (18, 10293233)]),
        ]),
        ('517/4', '603/4', [
            (0, 1, 24, 0, [(4, 58624269), (5, 47496980), (10, 3426990), (18, 7737707)]),
        ]),
        ('603/4', '1407/8', [
            (0, 1, 24, 0, [(4, 647552), (5, 125812373), (10, 1578338), (18, 2162381)]),
        ]),
        ('1407/8', '1641/8', [
            (0, 1, 24, 0, [(5, 138265022), (10, 1535004), (18, 2239693), (19, 2909336)]),
        ]),
        ('1641/8', '957/4', [
            (0, 1, 24, 0, [(5, 150868818), (10, 1503405), (12, 4009082), (18, 2422603)]),
        ]),
        ('957/4', '2233/8', [
            (0, 1, 24, 0, [(5, 164684329), (10, 1460061), (12, 3893499), (18, 2808388)]),
        ]),
        ('2233/8', '2605/8', [
            (0, 1, 24, 0, [(5, 179583358), (10, 1404006), (12, 3744025), (18, 3114814)]),
        ]),
        ('2605/8', '3039/8', [
            (0, 1, 24, 0, [(5, 195775953), (10, 1337859), (12, 3567633), (18, 3456125)]),
        ]),
        ('3039/8', '3545/8', [
            (0, 1, 24, 0, [(5, 213274214), (10, 1261476), (12, 3363942), (18, 3883472)]),
        ]),
        ('3545/8', '4135/8', [
            (0, 1, 24, 0, [(5, 232342451), (10, 1165095), (12, 3106924), (18, 4363492)]),
        ]),
        ('4135/8', '603', [
            (0, 1, 24, 0, [(5, 252927939), (10, 1056081), (12, 2816221), (18, 4653385)]),
        ]),
        ('603', '1407/2', [
            (0, 1, 24, 0, [(5, 275185199), (10, 927327), (12, 2472877), (18, 4237246)]),
        ]),
        ('1407/2', '743', [
            (0, 1, 24, 0, [(5, 283533023), (10, 875604), (12, 2334951), (18, 4018230)]),
        ]),
    ],
    [
        ('17/16', '119/96', [
            (0, 1, 24, 0, [(0, 148), (12, 190), (18, 32), (20, 73), (32, 37), (34, 282)]),
        ]),
        ('119/96', '833/576', [
            (0, 1, 24, 0, [(0, 1364), (12, 1887), (18, 571), (20, 56), (30, 4), (34, 3339)]),
        ]),
        ('833/576', '5831/3456', [
            (0, 1, 24, 0, [(0, 7931), (12, 8760), (18, 3227), (20, 67), (34, 17702)]),
        ]),
        ('5831/3456', '40817/20736', [
            (0, 1, 24, 0, [(0, 35024), (12, 28318), (18, 11970), (20, 64), (34, 65670)]),
        ]),
        ('40817/20736', '285719/124416', [
            (0, 1, 24, 0, [(1, 158764), (12, 67643), (18, 28248), (34, 180096)]),
        ]),
        ('285719/124416', '332375/124416', [
            (0, 1, 24, 0, [(1, 457080), (12, 150740), (18, 69313), (34, 454804)]),
        ]),
        ('332375/124416', '705623/248832', [
            (0, 1, 24, 0, [(1, 667280), (12, 202278), (18, 98473), (30, 8039), (34, 569721)]),
        ]),
        ('705623/248832', '1452119/497664', [
            (0, 1, 24, 0, [(1, 798541), (12, 230448), (18, 114681), (30, 13465), (34, 624140)]),
        ]),
        ('1452119/497664', '3', [
            (0, 2, 24, 0, [(1, 296755), (7, 6764), (12, 220581), (30, 31816), (32, 89330), (34, 118959)]),
            (2, 4, 24, 0, [(1, 856196), (12, 262574), (18, 133592), (30, 18227), (34, 535231), (36, 2459)]),
            (6, 8, 48, 0, [(1, 871275), (12, 261465), (18, 131249), (30, 7476), (34, 637930), (36, 291)]),
            (7, 8, 48, 0, [(1, 871275), (12, 261465), (18, 131249), (30, 7476), (34, 637930), (36, 291)]),
        ]),
        ('3', '73/24', [
            (0, 2, 24, 0, [(1, 307511), (7, 6870), (12, 228900), (30, 32275), (32, 93066), (34, 121244)]),
            (2, 4, 24, 0, [(1, 893331), (12, 279383), (18, 143332), (30, 18516), (34, 553636), (36, 2583)]),
            (12, 16, 48, 0, [(1, 908463), (12, 278242), (18, 140902), (30, 7589), (34, 656700), (36, 379)]),
            (26, 32, 80, 1, [(1, 893805), (12, 279347), (18, 143256), (30, 10999), (34, 647903), (36, 2171)]),
            (27, 32, 80, 1, [(1, 893805), (12, 279347), (18, 143256), (30, 10999), (34, 647903), (36, 2171)]),
            (28, 32, 80, 1, [(1, 893805), (12, 279347), (18, 143256), (30, 10999), (34, 647903), (36, 2171)]),
            (29, 32, 80, 1, [(1, 893805), (12, 279347), (18, 143256), (30, 10999), (34, 647903), (36, 2171)]),
            (30, 32, 80, 1, [(1, 893805), (12, 279347), (18, 143256), (30, 10999), (34, 647903), (36, 2171)]),
            (31, 32, 80, 1, [(1, 893805), (12, 279347), (18, 143256), (30, 10999), (34, 647903), (36, 2171)]),
        ]),
        ('73/24', '49/16', [
            (0, 2, 24, 0, [(1, 313040), (7, 6877), (12, 233114), (30, 32444), (32, 95177), (34, 122301)]),
            (2, 4, 24, 0, [(1, 914886), (12, 287960), (18, 148783), (30, 18269), (34, 562472), (36, 2312)]),
            (12, 16, 48, 0, [(1, 930404), (12, 286778), (18, 146251), (30, 7159), (34, 667721), (36, 76)]),
            (26, 32, 80, 1, [(1, 914037), (12, 288025), (18, 148921), (30, 11339), (34, 663123), (36, 2100)]),
            (27, 32, 80, 1, [(1, 914037), (12, 288025), (18, 148921), (30, 11339), (34, 663123), (36, 2100)]),
            (28, 32, 80, 1, [(1, 914037), (12, 288025), (18, 148921), (30, 11339), (34, 663123), (36, 2100)]),
            (29, 32, 80, 1, [(1, 914037), (12, 288025), (18, 148921), (30, 11339), (34, 663123), (36, 2100)]),
            (30, 32, 80, 1, [(1, 914037), (12, 288025), (18, 148921), (30, 11339), (34, 663123), (36, 2100)]),
            (31, 32, 80, 1, [(1, 914037), (12, 288025), (18, 148921), (30, 11339), (34, 663123), (36, 2100)]),
        ]),
        ('49/16', '295/96', [
            (0, 2, 24, 0, [(1, 315563), (7, 6923), (12, 235239), (30, 32659), (32, 95808), (34, 122935)]),
            (2, 4, 24, 0, [(1, 922484), (12, 292432), (18, 150767), (30, 18822), (34, 567025), (36, 2509)]),
            (12, 16, 48, 0, [(1, 938155), (12, 291230), (18, 148195), (30, 7587), (34, 672960), (36, 228)]),
            (26, 32, 80, 1, [(1, 923966), (12, 292319), (18, 150524), (30, 10827), (34, 669291), (36, 1981)]),
            (27, 32, 80, 1, [(1, 923966), (12, 292319), (18, 150524), (30, 10827), (34, 669291), (36, 1981)]),
            (28, 32, 80, 1, [(1, 923966), (12, 292319), (18, 150524), (30, 10827), (34, 669291), (36, 1981)]),
            (29, 32, 80, 1, [(1, 923966), (12, 292319), (18, 150524), (30, 10827), (34, 669291), (36, 1981)]),
            (30, 32, 80, 1, [(1, 923966), (12, 292319), (18, 150524), (30, 10827), (34, 669291), (36, 1981)]),
            (31, 32, 80, 1, [(1, 923966), (12, 292319), (18, 150524), (30, 10827), (34, 669291), (36, 1981)]),
        ]),
        ('295/96', '197/64', [
            (0, 2, 24, 0, [(1, 317040), (7, 6932), (12, 236278), (30, 32679), (32, 96345), (34, 123286)]),
            (2, 4, 24, 0, [(1, 928105), (12, 294587), (18, 152132), (30, 18742), (34, 569964), (36, 2482)]),
            (12, 16, 48, 0, [(1, 943845), (12, 293376), (18, 149538), (30, 7474), (34, 676373), (36, 190)]),
            (26, 32, 80, 0, [(1, 929575), (12, 294474), (18, 151890), (30, 10731), (34, 673371), (36, 1958)]),
            (27, 32, 80, 0, [(1, 929575), (12, 294474), (18, 151890), (30, 10731), (34, 673371), (36, 1958)]),
            (28, 32, 80, 0, [(1, 929575), (12, 294474), (18, 151890), (30, 10731), (34, 673371), (36, 1958)]),
            (29, 32, 80, 0, [(1, 929575), (12, 294474), (18, 151890), (30, 10731), (34, 673371), (36, 1958)]),
            (30, 32, 80, 0, [(1, 929575), (12, 294474), (18, 151890), (30, 10731), (34, 673371), (36, 1958)]),
            (31, 32, 80, 0, [(1, 929575), (12, 294474), (18, 151890), (30, 10731), (34, 673371), (36, 1958)]),
        ]),
        ('197/64', '37/12', [
            (0, 2, 24, 0, [(1, 318317), (7, 6954), (12, 237344), (30, 32783), (32, 96922), (34, 123603)]),
            (2, 4, 24, 0, [(1, 933483), (12, 296830), (18, 153581), (30, 18708), (34, 571724), (36, 2487)]),
            (24, 32, 80, 1, [(1, 894302), (12, 299851), (18, 160064), (30, 26054), (34, 587569), (36, 7023)]),
            (25, 32, 80, 1, [(1, 924236), (12, 297543), (18, 155111), (30, 15175), (34, 661214), (36, 3297)]),
            (26, 32, 80, 0, [(1, 934302), (12, 296767), (18, 153445), (30, 10995), (34, 676928), (36, 2044)]),
            (27, 32, 80, 0, [(1, 934302), (12, 296767), (18, 153445), (30, 10995), (34, 676928), (36, 2044)]),
            (28, 32, 80, 0, [(1, 934302), (12, 296767), (18, 153445), (30, 10995), (34, 676928), (36, 2044)]),
            (29, 32, 80, 0, [(1, 934302), (12, 296767), (18, 153445), (30, 10995), (34, 676928), (36, 2044)]),
            (30, 32, 80, 0, [(1, 934302), (12, 296767), (18, 153445), (30, 10995), (34, 676928), (36, 2044)]),
            (31, 32, 80, 0, [(1, 934302), (12, 296767), (18, 153445), (30, 10995), (34, 676928), (36, 2044)]),
        ]),
    ],
    [
        ('770', '6237/8', [
            (0, 2, 24, 0, [(3, 124576504), (7, 1935587), (12, 14297633), (30, 2851580), (32, 24929803), (34, 8824983)]),
            (4, 8, 48, 0, [(3, 41348346), (4, 417910910), (7, 3157299), (12, 14520718), (30, 6632489), (32, 27885093), (34, 15912145)]),
            (10, 16, 48, 0, [(4, 657440182), (7, 5087501), (12, 17131770), (30, 11720983), (32, 34782769), (34, 24193303)]),
            (22, 32, 80, 0, [(4, 657440182), (12, 17740298), (30, 14975075), (32, 37829074), (34, 28344522), (36, 6863968)]),
            (46, 64, 80, 0, [(4, 289929441), (5, 430048909), (12, 8252386), (30, 7383600), (32, 18901088), (34, 14406565)]),
            (188, 256, 80, 0, [(4, 654695076), (12, 17217069), (30, 17191118), (32, 39214921), (34, 30941992), (36, 7854359)]),
            (189, 256, 80, 0, [(4, 287883385), (5, 428972179), (12, 8140221), (30, 7791026), (32, 19155694), (34, 14900403)]),
            (190, 256, 80, 0, [(4, 286926702), (5, 427683197), (12, 8176200), (30, 8045429), (32, 19390942), (34, 15235623)]),
            (191, 256, 80, 0, [(4, 286073515), (5, 426546889), (12, 8211738), (30, 8305080), (32, 19628901), (34, 15579110)]),
            (192, 256, 80, 0, [(4, 284999529), (5, 425334418), (12, 8246997), (30, 8575902), (32, 19872241), (34, 15926317)]),
            (193, 256, 80, 0, [(4, 283925056), (5, 423991380), (12, 8284437), (30, 8846490), (32, 20113897), (34, 16282188)]),
            (194, 256, 80, 0, [(4, 282746973), (5, 422864922), (12, 8317249), (30, 9128341), (32, 20353131), (34, 16638284)]),
            (195, 256, 80, 0, [(4, 281754370), (5, 421384853), (12, 8355604), (30, 9422505), (32, 20606816), (34, 17009888)]),
            (196, 256, 80, 0, [(4, 280545002), (5, 419827926), (12, 8392603), (30, 9722409), (32, 20852528), (34, 17383326)]),
            (197, 256, 80, 0, [(4, 85167240), (5, 647737688), (12, 3234271), (30, 2987287), (32, 8687281), (34, 6814708)]),
            (99, 128, 80, 0, [(4, 86599158), (5, 657672487), (12, 3290992), (30, 3200215), (32, 8940711), (34, 7150096)]),
            (100, 128, 80, 0, [(4, 48913016), (5, 696070806), (12, 2312402), (13, 334744), (30, 1884734), (32, 6678550), (34, 5195399)]),
            (101, 128, 80, 0, [(5, 747314744), (12, 987641), (13, 790113), (32, 3489764), (34, 2293761)]),
            (102, 128, 80, 0, [(5, 740585151), (12, 995277), (13, 796222), (18, 3538790), (34, 2389089)]),
            (103, 128, 80, 0, [(5, 733013632), (12, 1001661), (13, 801330), (18, 3561479), (34, 2483457)]),
            (52, 64, 80, 0, [(5, 752645283), (12, 1036277), (13, 829023), (18, 3684562), (34, 2718862)]),
            (53, 64, 80, 0, [(5, 734940249), (12, 1054861), (13, 843889), (18, 3750622), (34, 2945621)]),
            (54, 64, 80, 0, [(5, 715385298), (12, 1072525), (13, 858019), (18, 3813419), (34, 3183046)]),
            (55, 64, 80, 0, [(5, 694076453), (12, 1088902), (13, 871123), (18, 3871689), (34, 3429974)]),
            (28, 32, 80, 0, [(5, 721445539), (12, 1126966), (13, 901572), (18, 4007030), (34, 3984140)]),
            (29, 32, 80, 0, [(5, 658136514), (12, 1128702), (13, 902961), (18, 4013205), (34, 4483219)]),
            (15, 16, 48, 0, [(5, 527618593), (12, 1), (18, 1)]),
        ]),
        ('6237/8', '3157/4', [
            (0, 2, 24, 0, [(3, 125514080), (7, 1954074), (12, 14342765), (30, 2880064), (32, 25043055), (34, 8893302)]),
            (4, 8, 48, 0, [(3, 47852044), (4, 413887991), (7, 3268204), (12, 14744509), (30, 6823961), (32, 28366652), (34, 16216242)]),
            (10, 16, 48, 0, [(4, 662397979), (7, 5122008), (12, 17181588), (30, 11860527), (32, 34897707), (34, 24346267)]),
            (22, 32, 80, 0, [(4, 662397979), (12, 17792785), (30, 15082869), (32, 37960259), (34, 28532227), (36, 6913593)]),
            (46, 64, 80, 0, [(4, 293411196), (5, 431612121), (12, 8298911), (30, 7438872), (32, 19006641), (34, 14542043)]),
            (47, 64, 80, 0, [(4, 293411196), (5, 431612121), (12, 8444170), (30, 8461348), (32, 19965705), (34, 15903661)]),
            (192, 256, 80, 0, [(4, 288530304), (5, 427107582), (12, 8293703), (30, 8638842), (32, 19974284), (34, 16072045)]),
            (193, 256, 80, 0, [(4, 287572133), (5, 425832909), (12, 8331891), (30, 8917701), (32, 20227495), (34, 16436304)]),
            (194, 256, 80, 0, [(4, 286359098), (5, 424311255), (12, 8368169), (30, 9200172), (32, 20472147), (34, 16796274)]),
            (195, 256, 80, 0, [(4, 285009357), (5, 423211052), (12, 8399072), (30, 9488171), (32, 20706310), (34, 17154804)]),
            (98, 128, 80, 0, [(4, 289695691), (5, 429710921), (12, 8539297), (30, 10137810), (32, 21294052), (34, 17990184)]),
            (99, 128, 80, 0, [(4, 85063623), (5, 665353964), (12, 3220431), (30, 3065473), (32, 8755356), (34, 7020414)]),
            (100, 128, 80, 0, [(5, 759596867), (12, 958236), (13, 766588), (32, 3339452), (34, 2159992)]),
            (101, 128, 80, 0, [(5, 753050676), (12, 966378), (13, 773102), (32, 3417254), (34, 2252148)]),
            (102, 128, 80, 0, [(5, 746051939), (12, 976573), (13, 781259), (18, 3472265), (34, 2352067)]),
            (103, 128, 80, 0, [(5, 738596347), (12, 986049), (13, 788838), (18, 3505965), (34, 2453359)]),
            (52, 64, 80, 0, [(5, 758326524), (12, 1016493), (13, 813192), (18, 3614208), (34, 2675812)]),
            (53, 64, 80, 0, [(5, 740454410), (12, 1035481), (13, 828385), (18, 3681722), (34, 2901253)]),
            (54, 64, 80, 0, [(5, 720918529), (12, 1053929), (13, 843143), (18, 3747314), (34, 3138585)]),
            (55, 64, 80, 0, [(5, 699371212), (12, 1070824), (13, 856658), (18, 3807377), (34, 3384769)]),
            (28, 32, 80, 0, [(5, 726758328), (12, 1105472), (13, 884378), (18, 3930566), (34, 3923339)]),
            (29, 32, 80, 0, [(5, 659818933), (12, 1104835), (13, 883869), (18, 3928304), (34, 4385766)]),
            (15, 16, 48, 0, [(5, 528616044)]),
        ]),
        ('3157/4', '799', [
            (0, 2, 24, 0, [(3, 126446813), (7, 1973371), (12, 14389029), (30, 2909466), (32, 25159535), (34, 8962627)]),
            (4, 8, 48, 0, [(3, 60808357), (4, 402665305), (7, 3486146), (12, 15155514), (30, 7137393), (32, 29259054), (34, 16736347)]),
            (5, 8, 48, 0, [(5, 780698744), (12, 1093662), (13, 874929), (32, 3297391), (34, 1963194)]),
            (24, 32, 80, 0, [(5, 780698744), (12, 983792), (13, 787035), (32, 3309378), (34, 2106180)]),
            (50, 64, 80, 0, [(5, 780698744), (12, 971873), (13, 777497), (32, 3414608), (34, 2256413)]),
            (51, 64, 80, 0, [(5, 780226760), (12, 988149), (13, 790518), (18, 3513408), (34, 2448814)]),
            (52, 64, 80, 0, [(5, 763989800), (12, 1004793), (13, 803834), (18, 3572618), (34, 2653761)]),
            (53, 64, 80, 0, [(5, 745952426), (12, 1021237), (13, 816989), (18, 3631094), (34, 2870962)]),
            (54, 64, 80, 0, [(5, 726003549), (12, 1039783), (13, 831825), (18, 3697014), (34, 3106283)]),
            (55, 64, 80, 0, [(5, 704451462), (12, 1057454), (13, 845964), (18, 3759844), (34, 3353290)]),
            (28, 32, 80, 0, [(5, 732117997), (12, 1092559), (13, 874048), (18, 3884691), (34, 3891650)]),
            (29, 32, 80, 0, [(5, 661145019), (12, 1091081), (13, 872865), (18, 3879432), (34, 4328550)]),
            (15, 16, 48, 0, [(5, 529366611)]),
        ]),
        ('799', '800', [
            (0, 1, 24, 0, [(5, 781608014), (12, 1085513), (13, 868411), (18, 3859622), (34, 4770345)]),
        ]),
        ('800', '51733/64', [
            (0, 1, 24, 0, [(5, 786296856), (12, 1068517), (13, 854814), (18, 3799212), (34, 4693365)]),
        ]),
        ('51733/64', '26133/32', [
            (0, 1, 24, 0, [(5, 791415445), (12, 1054965), (13, 843972), (18, 3751008), (34, 4631557)]),
        ]),
        ('26133/32', '13333/16', [
            (0, 1, 24, 0, [(5, 801242467), (12, 1029503), (13, 823601), (18, 3660499), (34, 4515539)]),
        ]),
        ('13333/16', '6933/8', [
            (0, 1, 24, 0, [(5, 820522131), (12, 963353), (13, 770684), (18, 3425283), (34, 4217958)]),
        ]),
        ('6933/8', '3733/4', [
            (0, 2, 24, 0, [(3, 138419023), (7, 2212071), (12, 14977513), (30, 3281164), (32, 26594316), (34, 9853096)]),
            (2, 4, 24, 0, [(4, 1), (5, 858301326), (12, 844271), (13, 675418), (32, 2715466), (34, 1718729)]),
            (12, 16, 48, 0, [(5, 858301326), (12, 843394), (13, 674715), (18, 2998755), (34, 2152575)]),
            (26, 32, 48, 0, [(5, 858301326), (12, 824352), (13, 659480), (18, 2931024), (34, 2452259)]),
            (27, 32, 48, 0, [(5, 857818591), (12, 843797), (13, 675038), (18, 3000194), (34, 2844798)]),
            (7, 8, 48, 0, [(5, 852934215), (12, 842672), (13, 674138), (18, 2996195), (34, 3418425)]),
        ]),
        ('3733/4', '1011', [
            (0, 1, 24, 0, [(5, 901322446), (12, 701567), (13, 561254), (18, 2494474), (34, 3054044)]),
        ]),
        ('1011', '4355/4', [
            (0, 1, 24, 0, [(5, 942593180), (12, 569597), (13, 455677), (18, 2025244), (34, 2474287)]),
        ]),
        ('4355/4', '10161/8', [
            (0, 1, 24, 0, [(5, 1034034885), (12, 268945), (13, 215156), (18, 956254), (34, 1164899)]),
        ]),
        ('10161/8', '5927/4', [
            (0, 1, 24, 0, [(4, 1), (5, 1133519087)]),
        ]),
        ('5927/4', '13829/8', [
            (0, 1, 24, 0, [(5, 1237531608)]),
        ]),
        ('13829/8', '16133/8', [
            (0, 1, 24, 0, [(4, 1), (5, 1350278954), (12, 1), (34, 1)]),
        ]),
        ('16133/8', '18821/8', [
            (0, 1, 24, 0, [(4, 1), (5, 1473107034), (12, 1), (34, 1)]),
        ]),
        ('18821/8', '21957/8', [
            (0, 1, 24, 0, [(5, 1605475216)]),
        ]),
        ('21957/8', '3202', [
            (0, 1, 24, 0, [(4, 1), (5, 1749449010), (12, 1), (13, 1), (18, 1), (33, 1), (34, 1)]),
        ]),
        ('3202', '3285', [
            (0, 1, 24, 0, [(5, 1774427922), (13, 1), (33, 1)]),
        ]),
    ],
]

def main():
    tree=ast.parse(Path(__file__).read_text(encoding='utf-8'))
    need(not any(isinstance(a,ast.Assert) for a in ast.walk(tree)),'syntax check')
    elementary_checks()
    for n in (11,12):
        G=groups(n)
        complex_sanity(n,G)
        print(f'{n}: group order {len(G)}, cycle and incidence checks, three complex Gram checks PASS')
    m11,m12lo,m12hi=[verify_band(n,b) for n,b in zip((11,12,12),BANDS)]
    need(m11[0]==m12lo[0]==F(17,16),'lower rays')
    need(m11[1]>=rays(11) and m12hi[1]>=rays(12),'upper rays')
    need(m12lo[1]<m12hi[0],'ordered endpoints')
    print(f'M11: ALL P; {len(BANDS[0])} closed P intervals, {m11[2]} row-profile cells')
    print(f'M12: P <= {m12lo[1]} or P >= {m12hi[0]}; {len(BANDS[1])+len(BANDS[2])} closed P intervals, {m12lo[2]+m12hi[2]} row-profile cells')
    print('PASS')

if __name__=='__main__':
    main()
