"""Rational check of the weighted-visit bound, conditional on the five stated rows."""
from fractions import Fraction as F

rho = [F(v,10**7) for v in (3841657,5891225,7143740,7733746,7924268,8315995)]
rows = (
    (F(14001,20000),F(0),F(77950485925286167,3000000000000000000),134893244510558085),
    (F(8001,20000),F(0),F(5331998405564551,60000000000000000),108017021570594150),
    (F(2001,20000),F(0),F(183741979280013399,1000000000000000000),100797126070416487),
    (F(3,10),F(11,10),F(0),100732769680814531),
    (F(1,5),F(7,4),F(0),100969687680837180),
)

def check():
    loglo = 2*sum(F(1,(2*i+1)*3**(2*i+1)) for i in range(24))
    D = 10**17
    e = wl = wh = rho[0]
    I = e*e/3
    H = F(0)
    if not (e>0 and len(rho)==len(rows)+1):
        raise ValueError("partition")
    for x,y,(m,a,s,k) in zip(rho,rho[1:],rows):
        v = y/x
        j,n = m.numerator,m.denominator
        if not (v>1 and m>0 and a>=0 and s>=0 and k>D):
            raise ValueError("row")
        # k/D <= v^m <= (k+1)/D
        u = D**n * v.numerator**j
        z = v.denominator**j
        if not k**n*z <= u <= (k+1)**n*z:
            raise ValueError("power")
        lo,hi = F(k,D),F(k+1,D)
        I += (1+a)*wl*x*(v*v*lo-1)/(2+m)
        H += s*wh*(hi-1)/(m*loglo*x)
        wl *= v*lo
        wh *= v*hi
        e += (1+a)*(y-x)
    if e>1:
        raise ValueError("outside box")
    result = (I+(1-e)*wl)/(H+wh/rho[-1])
    target = F(39363417438817,10**14)
    if result<=target:
        raise ValueError("insufficient")
    print("e",e,"lower floor at 1e-17",int(result*10**17),"bound >",target)
    return result

if __name__=="__main__":
    check()
