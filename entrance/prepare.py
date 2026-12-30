"""Generate exact controls for the two Bernstein tests."""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json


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
L = 48*32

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


def emit(folder, ids):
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


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    emit(Path(__file__).resolve().parents[1] / 'thirds', range(3,67,3))
