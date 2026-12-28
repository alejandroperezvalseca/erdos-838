"""Verificación exacta de §8 y generación de intervalos de entrada."""
import math, struct, itertools, collections, pathlib, sys
from fractions import Fraction as F
from math import factorial as fac, comb
from flint import arb as A, fmpq as Q, fmpq_poly as Poly, ctx
ctx.prec=320
ctx.threads=1
def check(b,*info):
    if not b: raise ValueError(info)

def polynomial():
    # serie inversa por recurrencia triangular, no por evaluación en muestras
    Y=Poly([0,1])
    S=Poly([Q(31,400)**i/fac(i+1) if i%2==0 else 0 for i in range(19)])**12
    T=[Q(1)]
    for i in range(1,19):
        T.append(-sum(T[i-j]*S[j] for j in range(1,i+1)))
    p=Poly([1]); v=p
    for t in T[1:]:
        v=Y*(v.derivative()-v)
        p=p+t*v
    return p
P=polynomial()
def exact(p):
    b=Q(492,25)
    check(p(b)>0>p(Q(9841,500)))
    limit=sum(b**i/fac(i) for i in range(64))/250000000000
    check(Q(4006,1000)*Q(369,10)/2/250000000000<Q(3,10**10))
    z=p
    for i in range(19):
        check(abs(z(b))<limit,'cola P',i)
        z=z.derivative()
    y=Poly([0,1]); q=[p]
    for i in range(4):
        for n in range(q[i].degree()+1):
            a=fac(i)-fac(n)*q[i][n]
            check(a==0 if n<=i else a>0,'H',i,n)
        q.append((i+1+y)*q[i]-y*q[i].derivative())
    for i,j,u,v,m in [(0,2,1,1,40),(0,3,1,2,42),(1,3,2,2,42)]:
        c=fac(i)*fac(j)-fac(u)*fac(v)
        r=fac(i)*q[j]+fac(j)*q[i]-fac(u)*q[v]-fac(v)*q[u]
        s=q[i]*q[j]-q[u]*q[v]
        check(m>s.degree() and m>=2*r.degree())
        for n in range(m+1):
            terms=[r[k]*(fac(n)//fac(n-k)) for k in range(min(n,r.degree())+1)]
            a=c*2**n-sum(terms)+fac(n)*s[n]
            check(a==0 if n<=i+j+1 else a>0,'det',i,j,n)
        check(c*2**m>sum(map(abs,terms)))
exact(P)
H=Q(31,200)
s=[A(0)]+[100*A((i-120)*H).exp() for i in range(1,135)]
t=[A(0)]+[A((i-1)*H).exp()/1000000 for i in range(1,146)]
N=95
x=[A(Q(i*9,25)) for i in range(-42,53)]
mu=[(-a).exp() for a in x]
p=[1/(1+a) for a in mu]
w=[Q(9,25)*a*(1-a) for a in p]
check(sum(w[i]/(1-p[i]) for i in range(N))<A(Q(369,10)))
P0=list(map(A,P.coeffs()))
P1=list(map(A,P.derivative().coeffs()))
def evalp(c,y):
    v=c[-1]
    for a in c[-2::-1]: v=v*y+a
    return v
def profile(y,extend=False):
    if not extend:
        if y>Q(9841,500): return A(0),A(0)
        check(y<Q(9841,500))
    z=evalp(P0,y)
    if not extend:
        if z<0: return A(0),A(0)
        check(z>0)
    E=(-y).exp()
    return z*E,(evalp(P1,y)-z)*E

def knots(i,g):
    r=s[i]
    if i==0: return [A(0)]
    lo=A(Q(g-1,g))
    v=1-A(Q(1141,50))/r
    if v>lo: lo=v
    else: check(v<lo)
    hi=A(Q(39,40) if i>120 and g==1 else 1)
    if r<Q(3,100): inside=[]
    elif r<3:
        check(r>Q(3,100))
        inside=[lo+(hi-lo)*h/3 for h in (1,2)]
    else:
        check(r>3)
        inside=[]
        for a in [1040,520,260,130,65,28]:
            y=1-A(a)/100/r
            if lo<y<hi: inside.append(y)
            else: check(y<lo or y>hi)
    nodes=[lo]+inside+[hi]
    check(all(a<b for a,b in zip(nodes,nodes[1:])))
    return nodes

plans=[
 (56,1,[(.355,0,32),(.81,33,56)]),
 (28,.50,[(.22,0,11),(.60,12,20),(.81,19,28)]),
 (32,.52,[(.22,0,10),(.295,5,16),(.57,13,22),(.81,21,32)]),
 (40,.45,[(.18,0,9),(.355,8,19),(.57,18,28),(.81,26,38),(.98,36,40)]),
 (40,.57,[(.18,0,10),(.355,6,16),(.375,10,21),(.57,18,29),(.81,27,39),(.95,34,40)]),
 (36,.83,[(.18,0,12),(.43,9,21),(.575,16,27),(.77,20,36)]),
 (32,1,[(.18,0,10),(.255,5,16),(.4,10,22),(.77,18,32)]),
 (40,1,[(.18,0,9),(.255,5,17),(.335,11,25),(.81,23,40)]),
 (32,.975,[(.29,0,17),(.81,18,32)])]
def plan(i,g):
    if g==40: return plans[0]
    for j,k in enumerate([8,40,250,1600,4000,21000],1):
        if s[i]<Q(k,1000): return plans[j]
        check(s[i]>Q(k,1000))
    return plans[7 if i<=120 else 8]
groups=[(i,1) for i in range(135)]+[(i,40) for i in range(121,125)]
def inventory():
    cnt=collections.Counter()
    total=0
    for i,g in groups:
        n=len(knots(i,g)); cnt[n]+=1
        K,_,refs=plan(i,g)
        check({h for _,a,b in refs for h in range(a,b+1)}==set(range(K+1)))
        total+=146*n*(K+1)
    check(cnt=={1:1,2:72,3:5,4:34,6:7,7:5,8:15},cnt)
    check(total==2621138,total)
inventory()

def pair(v):
    check(v.is_finite())
    l=float(v.lower()); h=float(v.upper())
    if not A(l)<=v.lower(): l=math.nextafter(l,-math.inf)
    if not v.upper()<=A(h): h=math.nextafter(h,math.inf)
    check(math.isfinite(l) and math.isfinite(h) and A(l)<=v.lower() and v.upper()<=A(h),v,l,h)
    return struct.pack('<dd',-l,h)

def bern(k):
    # Polares de Bernstein. La j-ésima ordenada en [l,r] evalúa
    # la forma multiafín simétrica en d-j copias de l y j de r.
    for a in p:
        z=[(b+(c-b)*a)/100000 for b,c in zip([0,26299,26299,26299,74073,74073],[0,22868,22868,50527,74073,74073])]
        polys=[z]
        for _ in range(3):
            f=polys[-1]; polys.append([(len(f)-1)*(y-x) for x,y in zip(f,f[1:])])
        def polar(f,args):
            for arg in args: f=[x+(y-x)*arg for x,y in zip(f,f[1:])]
            return f[0]
        for m in range(k+1):
            l,e,r=[A(Q(i,k)) for i in (max(0,m-1),m,min(k,m+1))]
            for u,pt in [(0,e),(1,e),(0,l),(0,r)]:
                yield polar(polys[u],[pt]*(5-u))
            for u,sign in [(1,1),(2,1),(2,-1),(3,1)]:
                d=5-u
                yield max([A(0)]+[(sign*polar(polys[u],[l]*(d-j)+[r]*j)).upper() for j in range(d+1)])

def common():
    yield A(Q(173,200)); yield A(Q(497,2000))
    yield from x
    for i in range(N):
        for j in range(N):
            d=1-(1-p[i])*(1-p[j])
            yield w[i]*w[j]/d
            yield w[j]*(1-p[i])/d
            yield w[j]/(p[i]-p[j]) if i!=j else A(Q(9,25))

def weak(j,g):
    for i in range(N):
        z,dz=profile(t[j]*mu[i])
        ell=(1-z)/(g*(1-p[i]))
        u=1+p[i]*ell
        yield u
        yield w[i]*ell
        yield u-1+t[j]*dz/g

def strong(i,g):
    r=s[i]
    k1=[]
    for j in range(N):
        y=r*mu[j]; a,b=profile(y)
        yield a
        yield -y*b
        k1.append(w[j]*(1-a)/(1-p[j]))
    def curve(alpha):
        k=[]; dk=[]
        for j in range(N):
            if i==0: k.append(A(0)); dk.append(A(0)); continue
            y=r*(mu[j]+(1-alpha))
            z,dz=profile(y,True)
            b=1-alpha*p[j]
            k.append(w[j]*alpha*(1-z)/b)
            dk.append(w[j]*((1-z)/b**2+alpha*r*dz/b))
            check(dk[-1]>0 and k[-1]>=0)
        return k,dk
    nodes=knots(i,g)
    prev,der=curve(nodes[0])
    controls=[prev]
    for a in nodes[1:]:
        nxt,dn=curve(a)
        step=(sum(nxt)-sum(prev))/sum(der)
        check(step>0)
        controls.append([b+step*d for b,d in zip(prev,der)])
        prev,der=nxt,dn
    controls.append(curve(A(plan(i,g)[1]))[0])
    for control in controls:
        for a,b in zip(control,k1):
            yield a.min(b)
            yield (a-b).max(A(0))
if __name__=='__main__':
    print('§8 y cobertura OK')
    for j in [0,1,58,59,68,71,72,73,81,85,90,94,97,99,100,101,110,120,121,134]:
        print(j,float(s[j]),plan(j,1)[:2],len(knots(j,1)))
