"""Generate exact controls for the two Bernstein tests."""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import sys


def load():
    script = Path(__file__).resolve().parents[1] / 'reversal/profiles.py'
    assert sha256(script.read_bytes()).hexdigest() == (
        '69a13226f890e9286eec72be9ace94a271152a0015943514c79d825ac9c9b2c4')
    spec = spec_from_file_location('profile', script)
    profile = module_from_spec(spec)
    spec.loader.exec_module(profile)
    return profile


U = 10**9
DEN = 10**8
S = 40*2**42
L = 48*64

def logs(x):
    assert x >= 1
    j=0
    while x>2:
        x /= 2
        j += 1
    def series(v):
        z=(v-1)/(v+1)
        lo=2*sum(z**h/h for h in range(1,40,2))
        return lo,lo+2*z**41/(41*(1-z*z))
    a,b=series(Q(2))
    c,d=series(x)
    return a*j+c,b*j+d


def regular(folder, ids):
    _,m=load().load(folder)
    assert m.P==64000 and m.RK==60000000 and m.K==48
    for j in range(1,L+1):
        a,b=logs(Q(L,j))
        print(a*S//1,-((-b*S)//1))
    mean=[14*DEN]
    for p in m.CUTS[1:-1]:
        t=logs(Q(m.P,p))[1]*m.P/(m.P-p)
        mean.append(-((-t*DEN)//1))
    assert len(mean)==55
    print(*mean)
    allrows=m.rows()
    print(len(ids))
    for beta in ids:
        row=allrows[beta//3-1]
        assert row[0]==beta
        print(beta)
        mm,ends,cost=m.controls(row)
        assert len(ends)==110 and m.EXPECTED[beta//3-1][1]==cost
        for n,(p,_,c,h,y) in enumerate(ends):
            hi=ends[n|1][0]
            print(p,hi,hi-ends[n&~1][0],mm*100,c*100,h*100,
                  U*y[-1][2]//(2*m.RH*m.RK))
            for i,(k,G,_,_,_,_) in enumerate(y):
                def bern(j,d):
                    num=y[i][j]
                    if i%2:
                        num=4*num-y[i-1][j]-y[i+1][j]
                        d*=2
                    return U*num//d
                w=2*m.RH*m.RK
                print(k,U*G//m.RH,bern(3,w),bern(4,w*m.R),bern(5,m.RH*m.R))
        for p,a,*_ in ends:
            for q,b,*_ in ends:
                print(*m.ratios(p,a,q),*m.ratios(q,b,p))


def primitive(values, lam):
    u=values+[Q(0)]
    points=[(u[n//2]+u[(n+1)//2])/2 for n in range(7)]
    controls=[Q(0)]
    for i in range(3):
        controls.append(controls[-1]+u[i]*lam/6)
        controls.append(controls[-1]+u[i+1]*lam/6)
    return points,controls


def variant(z, beta, entry, m):
    p,_,c,h,y=z
    lam=Q(y[6][0],m.RK)
    if entry is None:
        gamma=Q(c,m.R)
        g=[Q(y[i][1],m.RH) for i in (0,2,4)]
        u=[Q(h,m.R)*a for a in g]
    else:
        assert len(entry)==7 and all(type(t) is int for t in entry)
        gamma,r,s,t,a,b,d=(Q(v,U) for v in entry)
        g,u=[a,b,d],[r,s,t]
    assert 0<=gamma<=1-beta and g[0]<=1 and lam*g[0]<=2*beta
    dg=[x-y for x,y in zip(g,g[1:]+[Q(0)])]
    du=[x-y for x,y in zip(u,u[1:]+[Q(0)])]
    assert Q(1,3)>=dg[0]>=dg[1]>=dg[2]>0
    assert all(0<=v<=w for v,w in zip(du,dg))
    G,A=primitive(g,lam)
    H,B=primitive(u,lam)
    return gamma,G,A,H,B


def emit(folder, rows):
    ids=list(map(int,rows))
    _,m=load().load(folder)
    assert m.P==64000 and m.RK==60000000 and m.K==48
    for j in range(1,L+1):
        a,b=logs(Q(L,j))
        print(a*S//1,-((-b*S)//1))
    mean=[14*DEN]
    for p in m.CUTS[1:-1]:
        t=logs(Q(m.P,p))[1]*m.P/(m.P-p)
        mean.append(-((-t*DEN)//1))
    assert len(mean)==55
    print(*mean)
    allrows=m.rows()
    print(len(ids))
    for beta in ids:
        row=allrows[beta//3-1]
        assert row[0]==beta
        print(beta)
        mm,ends,cost=m.controls(row)
        assert len(ends)==110 and m.EXPECTED[beta//3-1][1]==cost
        for version in [None,rows[str(beta)]]:
            if version is not None:
                assert len(version)==55 and version[0] is None
            total=Q(0)
            for n,(p,_,c,h,y) in enumerate(ends):
                hi=ends[n|1][0]
                wid=hi-ends[n&~1][0]
                entry=None if version is None else version[n//2]
                gamma,G,A,H,B=variant(ends[n],Q(beta,100),entry,m)
                total+=A[-1]*wid/(2*m.P)
                assert gamma*U==gamma*U//1
                print(p,hi,wid,mm*100,gamma*U//1,U*B[-1]//1,U*A[-1]//1)
                for i,(k,*_) in enumerate(y):
                    t=Q(k,m.RK)
                    f=Q(mm,m.R)*t+A[i]
                    psi=gamma*t+B[i]
                    dpsi=gamma+H[i]
                    print(k,U*G[i]//1,U*f//1,U*psi//1,U*dpsi//1)
            for p,a,*_ in ends:
                for q,b,*_ in ends:
                    print(*m.ratios(p,a,q),*m.ratios(q,b,p))
        print(-((-total*10**14)//1))

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    folder = Path(__file__).resolve().parents[1] / 'thirds'
    if sys.argv[1:] == ['regular']:
        regular(folder, range(3,67,3))
    elif sys.argv[1:] == ['changed']:
        emit(folder, json.loads(Path(__file__).with_name('coef.json').read_bytes()))
    else:
        raise SystemExit('Specify regular or changed')
