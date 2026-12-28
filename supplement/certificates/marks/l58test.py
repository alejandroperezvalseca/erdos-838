"""Exact regression checks for the binary64 arithmetic of l59proof.cpp."""
import sys,math,random
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
import l58coef as c

def check(name='l59proof_lib.so',count=6000):
    R=random.Random(5828122026)
    special=[0.,-0.,.5,-1.,1.,.1,-.1,math.nextafter(0.,1.),math.nextafter(0.,-1.),2.**-1022,-2.**-1022]
    def pick():
        if R.randrange(5)==0:return R.choice(special)
        return math.ldexp(R.random()-.5,R.choice([R.randrange(-1024,500),R.randrange(-25,25)]))
    rows=[sorted((pick(),pick()))+sorted((pick(),pick())) for _ in range(count)]
    rows.extend([[a,a,b,b] for a in special for b in special])
    data=np.array(rows)
    out=np.full((len(rows),7,2),np.nan)
    assert c.library(name).itest58(len(rows),c.ptr(data),c.ptr(out))==1
    assert np.isfinite(out).all()
    for v,z in zip(rows,out):
        a,b,d,e=map(Q,v)
        pos=lambda x:max(Q(0),x)
        xa=(a,b)
        yp=(pos(d),pos(e))
        mul=lambda r,s:[x*y for x in r for y in s]
        for (l,u),hits in zip(z,[(a+d,b+e),(a-e,b-d),mul(xa,(d,e)),mul(xa,yp),mul((pos(a),pos(b)),yp),mul(xa,[d]),(a/37,b/37)]):
            assert Q(float(l))<=min(hits) and Q(float(u))>=max(hits),(v,(l,u),hits)
            assert Q(math.nextafter(float(l),math.inf))>min(hits) and Q(math.nextafter(float(u),-math.inf))<max(hits)
    print('enclosures and optimal endpoints',7*len(rows))
if __name__=='__main__':check(*sys.argv[1:])
