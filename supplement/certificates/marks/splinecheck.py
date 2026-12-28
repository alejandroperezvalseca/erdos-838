"""Exact check of the log concavity and first zero of the exponential spline control."""
from fractions import Fraction as Q
from math import comb,factorial
from itertools import zip_longest

def times(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return r
def minus(p,q):return [a-b for a,b in zip_longest(p,q,fillvalue=0)]
def der(p):return [i*x for i,x in enumerate(p) if i]
def val(p,x):
    r=0
    for a in reversed(p):r=r*x+a
    return r
def coeffs(m=9,h=Q(9,50),d=18):
    # reciprocal of [sinh(hD/2)/(hD/2)]^(m+1) mod D^(d+1)
    s=[(h/2)**j/factorial(j+1) if j%2==0 else Q(0) for j in range(d+1)]
    series=[Q(1)]
    for i in range(m+1):series=times(series,s)[:d+1]
    inv=[Q(1)]
    for i in range(1,d+1):
        inv.append(-sum(series[k]*inv[i-k] for k in range(1,i+1)))
    assert times(series,inv)[:d+1]==[1]+[0]*d
    p=[Q(0)]*(d+1)
    t=[Q(1)]
    for v in inv:
        for i,k in enumerate(t):p[i]+=v*k
        t=[0]+minus(der(t),t)
    return p
def bern(p,b):
    n=len(p)-1
    v=[c*b**j/comb(n,j) for j,c in enumerate(p)]
    return [sum(comb(i,j)*v[j] for j in range(i+1)) for i in range(n+1)]
def positive(p,b,depth=16):
    def split(c,l):
        if min(c)>0:return 1,min(c)
        assert l and c[0]>0 and c[-1]>0
        left=[];right=[]
        while c:
            left.append(c[0]);right.append(c[-1])
            c=[(x+y)/2 for x,y in zip(c,c[1:])]
        n,a=split(left,l-1);m,b=split(right[::-1],l-1)
        return n+m,min(a,b)
    return split(bern(p,b),depth)
def check(m,h):
    print('parameters',m,h,18)
    p=coeffs(m,h,18)
    hi=next(Q(i) for i in range(1,201) if val(p,Q(i))<0)
    lo=hi-1
    assert p[0]==1 and val(p,lo)>0 and val(p,hi)<0
    for i in range(64):
        y=(lo+hi)/2
        if val(p,y)>0:lo=y
        else:hi=y
    print('root between',lo,hi,'near',float(lo))
    assert val(p,lo)>0 and val(p,hi)<0
    t=der(p)
    for name,q in [('P-Pprime',minus(p,t)),('Pprime^2-P Psecond',minus(times(t,t),times(p,der(t))))]:
        n,v=positive(q,hi)
        print(name,'leaves',n,'min greater or equal to',int(v*10**12),'/10^12')

if __name__=='__main__':
    for m,h in [(9,Q(18,100)),(11,Q(155,1000)),(11,Q(16,100)),(9,Q(17,100))]:
        check(m,h)
