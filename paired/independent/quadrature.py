"""Paired marks. Check the integral by endpoint samples and polynomial integration."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from math import factorial
from hashlib import sha256
import json

R, P = 10**7, 40**3
T = P**2 * 4096
K, N, M = 52, 44, 40
CUT = [i**3 for i in range(20)] + [1600*i for i in range(5,41)]
H, Q, Z = 47, 2**88, 2**60
D, S = P*N*2**H, M*2**22


def require(test):
    if not test:
        raise ArithmeticError("certificate check failed")


def inputs():
    raw = Path(__file__).resolve().parents[1].joinpath('rows.json').read_bytes()
    require(sha256(raw).hexdigest() == 'eede741b7550b6a3e18aaab114d874207f5b43c9f8a326cc477621212cd3a27a')
    for row in json.loads(raw):
        beta = F(row[0],100)
        require(0 < beta < 1 and len(row) == 25)
        ends, cost = [], F(0)
        for i,(l,r) in enumerate(zip(CUT,CUT[1:])):
            z = F(1) if r == P and row[0] >= 54 else F(l+r,2*P)
            def value(j):
                v = row[j:j+6]
                while len(v)>1:
                    v = [(1-z)*a+z*b for a,b in zip(v,v[1:])]
                return v[0]
            a, A, c, t = map(round,(value(1),value(7)/(2-z),value(13),value(19)))
            require(0 < a <= R and 0 < A and A*(2*P-l) <= R*P)
            require(a*A <= 2*beta*R**2 and 0 <= c <= (1-beta)*R and 0 <= t <= R)
            cost += F((r-l)*a*A,2*P*R**2)
            ends.extend((i,p,a,A,c,t) for p in (l,r))
        yield 1-beta, -(-cost*10**14//1), ends


@cache
def envelope(i,p,q):
    # Evaluate tangents by differentiation. Use the actual value if larger.
    y, x = F(q,P), F(p,P)
    if not q:
        return T, int(T*(1-x))
    z = F(CUT[i]+CUT[i+1],2*P)
    def g(w):
        return w/(w+2*(1-w)*y)
    dg = 2*y/(z+2*(1-z)*y)**2
    tangent = g(z)+(x-z)*dg
    jt = (1-z)*tangent-(x-z)*g(z)
    return -(-T*max(g(x),tangent)//1), -(-T*max((1-x)*g(x),jt)//1)


@cache
def axis(a,A,c,t,m):
    # k in units 1/(2R), H in 1/(2R), W and K in 1/(8R^3), K' in 1/(2R^2).
    result = []
    for i in range(3):
        h = (2-i)*a
        integral = i*(4-i)*a*A
        result.append((i*A,h,R*(4*m*i*A+integral),4*R*c*i*A+t*integral,2*R*c+t*h))
    return result


def table(left,right,m):
    i,p,a,A,c,t = left
    j,q,b,B,f,v = right
    g,J = envelope(i,p,q)
    gq,L = envelope(j,q,p)
    r,s = (P-p)*(T//P),(P-q)*(T//P)
    d = T-r*s//T
    X,Y = axis(a,A,c,t,m),axis(b,B,f,v,m)
    # P = constant + E*linear + E*(1-E)*extra. Units 1/(16 T R^4).
    coeff = []
    for u,w in ((0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)):
        k,h,W,U,der = X[u]
        l,hq,Wq,Uq,_ = Y[w]
        rho = 4*R*R*T-2*R*(r*k+s*l)-d*k*l
        require(rho >= 0)
        first,second = 2*R*r+d*l,2*R*s+d*k
        const = 2*R*rho*hq
        linear = 2*R*rho*(h-2*(R-m))+first*W+second*Wq-2*R*(J*U+L*Uq)
        extra = 2*rho*der+(first+2*R*J)*U
        coeff.append((K*K*const,K*(linear+extra),-extra))
    common = 16*T*R**4
    # Values of P1/E at E=0, P1/E at E=1 and P2/E.
    intercept = 16*T*R**3*(m+c)+8*R*a*A*r*(R+t)
    end = 16*R**3*(T*m-c*g)+8*R*a*A*(R*r-t*J)
    other = 16*R**3*(T*m-f*gq)+8*R*b*B*(R*s-v*L)
    den = common*K*K
    out = [0]
    for e in range(1,K+1):
        values = [x+e*(y+e*z) for x,y,z in coeff]
        low = min(e*((K-e)*intercept+e*end),e*K*other,*values)
        for n in range(0,8,2):
            x,y,z = values[n],values[n+1],values[(n+2)%8]
            curvature = x+z-2*y
            require(curvature >= 0)
            h = 2*(x-y)+curvature
            if 0 < h < 4*curvature:
                low = min(low,x-h*h//(8*curvature)-int(h*h%(8*curvature)!=0))
        out.append(-((low-e*K*common)*Q//den))
    require(min(out)>=0 and max(out)<=4*Q)
    return out


def grid(first):
    pts = {i*(D//P) for i in CUT if i}
    for j in range(2,H+1):
        a = D >> j
        pts.update(range(a,2*a,a//N))
    if first:
        pts.update(D-x for x in pts.copy() if D>>20 <= x <= D//2 and x)
        pts.update(range(D-(D>>20),D,(D>>20)//N))
    else:
        pts.update(range(D//2,D,D//(2*N)))
    require(min(pts)==D>>H and max(pts)==D)
    return sorted(pts)


def exp_bound(n,d,upper):
    # Enclose exp(-n/d) in units of 1/Q by Taylor bounds and 12 squarings.
    if n >= 96*d:
        return int(upper)
    b = 4096*d
    val = 4*b*(6*b**3-6*n*b*b+3*n*n*b-n**3)
    if upper:
        val += n**4
    div = 24*b**4
    x = (Q*val+(div-1 if upper else 0))//div
    pad = Q-1 if upper else 0
    for _ in range(12):
        x = (x*x+pad)//Q
    return x


def exps(num,den,upper):
    # For each of the 40 mantissas start at its own argument.
    scale = Q//Z
    adj = scale-1 if upper else 0
    pad = Q-1 if upper else 0
    base = [exp_bound(num*j,den*S,upper) for j in range(M,2*M)]
    result = [Z]
    for _ in range(42):
        result.extend((v+adj)//scale for v in base)
        base = [(v*v+pad)//Q for v in base]
    result.append((base[0]+adj)//scale)
    return result


def lower(xs,ys):
    vals = [0]*(42*M+2)
    mids = [(a+b,b-a) for a,b in zip(ys,ys[1:])]
    for a,b in zip(xs,xs[1:]):
        # x = midpoint of the two reciprocal coordinates minus one.
        n = D*(a+b)-2*a*b
        den = 2*a*b
        coeff = 4*den*(b-a)*Q
        weight = sum(coeff*h//((a+b)*(2*D*den+y*n)) for y,h in mids)
        for j,e in enumerate(exps(n,den,False)):
            vals[j] += weight*e
    require(min(vals)>0)
    return vals


def pieces(grid):
    # Keep both traces at shared endpoints, even when the lower limit is positive.
    for i,(l,r) in enumerate(zip(CUT,CUT[1:])):
        left, right = l*(D//P), r*(D//P)
        points = [x for x in grid if left <= x <= right]
        require(points[0]==max(left,D>>H) and points[-1]==right)
        yield i,left,right,points


def qweights(x,ys):
    # Integrate each linear coordinate times the chord of 1/d by Simpson's rule.
    out = []
    for _,l,r,pts in ys:
        u = v = 0
        for a,b in zip(pts,pts[1:]):
            f = D*(a+x)-a*x
            g = D*(b+x)-b*x
            scale = Q*D*(b-a)
            den = 6*(r-l)*f*g
            u -= -(scale*((3*r-2*a-b)*g+(3*r-2*b-a)*f))//den
            v -= -(scale*((2*a+b-3*l)*g+(2*b+a-3*l)*f))//den
        out.extend((u,v))
    return out


def moments(a,b,l,r,side,j):
    # Boole's five-point rule integrates the quartic exactly.
    h = b-a
    require(0<h<=a)
    sums = [0,0]
    for k,w in enumerate((7,32,12,32,7)):
        mark = 4*(a-l)+h*k
        gamma = 4*a*k+h*k*(4-k)
        term = w*(mark if side else 4*(r-l)-mark)*(gamma if j else 16*a-gamma)
        sums[0] += term*(4-k)
        sums[1] += term*k
    require(min(sums)>=0)
    return sums[0]*h,sums[1]*h,90*4*(r-l)*4*16*a*D


def columns(l,r,pts,ys):
    # Accumulate contributions of adjacent fine cells to each exponential value.
    prev = qweights(pts[0],ys)
    carry = [[0]*len(prev) for _ in range(2)]
    for a,b in zip(pts,pts[1:]):
        cur = qweights(b,ys)
        w = [carry,[[0]*len(prev) for _ in range(2)]]
        for j in (0,1):
            for side in (0,1):
                u,v,den = moments(a,b,l,r,side,j)
                dest = w[j][side]
                for i,(x,y) in enumerate(zip(prev,cur)):
                    dest[i] += (x*u+y*v+den-1)//den
        yield a,w[0][0]+w[0][1]
        prev,carry = cur,w[1]
    yield pts[-1],carry[0]+carry[1]


def tail(matrix):
    # Exact half-lengths in q. Trapezoids on [0,24] of step 1/144.
    widths = [b-a for a,b in zip(CUT,CUT[1:]) for _ in range(2)]
    line = [sum(w*x for w,x in zip(widths,col)) for col in zip(*matrix)]
    line.append(line[-1])
    steps = 144
    total = 0
    for i in range(24*steps+1):
        j,r = divmod(K*exp_bound(i,steps,True),Q)
        total += (1 if i in (0,24*steps) else 2)*(line[j]*(Q-r)+line[j+1]*r)
    val = F(total,4*P*Q*Q*steps)+F(1,2**23)+F(4*40,2**20)
    ratio = val/(1-F(2,2**20))
    require(ratio<=1)
    return -(-ratio*10**9//1)


def main():
    v, log = F(1,2**22), F(7,10)
    require(sum(log**i/factorial(i) for i in range(4))>2)
    require(v*(1+22*log)/(1-v)+v*(22*log)**2/2 < F(1,28000) < F(175,10**6))
    require(999825*(1+F(M+1,4*M**3)) < 10**6)
    require((1+H*log)/(1-F(1,2**H)) < H+2 and 24*40 < 2**20)
    xs,ys = grid(True),grid(False)
    rows = list(inputs())
    require(len(rows)==22 and len(CUT)==56)
    print("cells",len(xs)-1,len(ys)-1,"knots",42*M+2,"bins",len(CUT)-1,"steps",K)
    z = lower(xs,ys)
    # Units of 1/(Q^2 Z) for the upper integrals.
    upper = [[4*(H+2)*Q**2*Z//2**H]*len(z) for _ in rows]
    tails = []
    for i,l,r,pts in pieces(xs):
        block = [(w,[divmod(K*e,Z) for e in exps(D-x,x,True)])
                 for x,w in columns(l,r,pts,list(pieces(ys)))]
        for (m,_,ends),acc in zip(rows,upper):
            vals = [table(a,b,int(R*m)) for a in ends[2*i:2*i+2] for b in ends]
            if i==54:
                tails.append(tail(vals[len(ends):]))
            cols = list(zip(*vals))
            for weights,arg in block:
                line = [sum(map(int.__mul__,weights,col)) for col in cols]
                line.append(line[-1])
                for n,(j,rem) in enumerate(arg):
                    acc[n] += line[j]*(Z-rem)+line[j+1]*rem
    require(len(tails)==len(rows))
    for (m,cost,_),acc,t in zip(rows,upper,tails):
        ratios = [F(a,Q*b) for a,b in zip(acc,z)]
        peak = max(ratios)
        print("beta100",100*(1-m),"sigma14",cost,"max9",-(-peak*10**9//1),
              "index",ratios.index(peak),"tail9",t)
        require(peak<=F(999825,10**6))


if __name__ == '__main__':
    main()
