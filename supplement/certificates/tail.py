"""Integer checker for (7) of the supplement. Run python3 -I -B tail.py."""
from functools import cache
from math import comb, factorial
from fractions import Fraction as F
from pathlib import Path
import json

# Q scales final lower bounds, S scales intermediate intervals for log and exp.
Q, S, N = 10**14, 1 << 576, 60
D, H = 192 * (1 << 15), 10**7  # denominators of the nodes and of the witnesses
CUT4 = (0, 1, 2, 4, 8, 16, 32)  # four times eta
ZNUM = ((0, 26299, 26299, 26299, 74073, 74073),
        (0, 22868, 22868, 50527, 74073, 74073))

def require(test):
    if not test:
        raise ValueError("invalid input or inequality")

def grid(n, last):
    return [0] + [((192 // n) << k) * (n + j)
            for k in range(last + 15) for j in range(n)] + [D << last]

ANCHORS = grid(3, 6)
MARKS = grid(64, 8) + [None]

def small_log(p, q):
    # q <= p <= 2q, w = (p-q)/(p+q) in [0,1/3].
    # Each w^(2j+1) has floor loss < 9/8 in units of S^(-1).
    # 2*192*(9/8+1)+1 < 900 including the geometric tail.
    a, b = p - q, p + q
    v = S*a//b
    a, b = a*a, b*b
    r = 0
    for j in range(1, 385, 2):
        r += v//j
        v = (v*a)//b
    return 2*r

LOG2 = small_log(2, 1)
def log_bounds(p, q):
    require(p >= q > 0)
    k = p.bit_length() - q.bit_length()
    if (q << k) > p:
        k -= 1
    v = small_log(p, q << k) + k*LOG2
    return v, v + (k+1)*900

@cache
def logs(n):
    # lambda(y), log(1+y), y = n/(50D)
    return (*log_bounds(n+50*D, n), *log_bounds(n+50*D, 50*D))

@cache
def series(d):
    # floor of S*(-d/4)^i/i! and the first omitted absolute coefficient
    coef = [S*(-d)**i//(4**i*factorial(i)) for i in range(1, N+1)]
    tail = S*d**(N+1)//(4**(N+1)*factorial(N+1)) + 1
    ga = sum((-v-1)//i for i, v in enumerate(coef, 1)) - tail
    gb = sum(-v//i + 1 for i, v in enumerate(coef, 1)) + tail
    return coef, tail, ga, gb

@cache
def U(d, n):
    lo, hi = logs(n)[:2]
    if d == 0:
        return lo, hi
    coef, tail = series(d)[:2]
    # J_i = int_0^1 z^i/(y+z) dz. Keep full intervals even for y > 1.
    err = tail*hi//S + 1
    a, b = lo*S, hi*S
    for i, c in enumerate(coef, 1):
        lo, hi = (max(0, (S*50*D - i*n*hi)//(i*50*D)),
                  (S*50*D - i*n*lo)//(i*50*D) + 1)
        require(0 <= lo <= hi)
        if c < 0:
            a += c*hi
            b += (c+1)*lo
        else:
            a += c*lo
            b += (c+1)*hi
    return max(0, a//S - err), b//S + 1 + err

@cache
def kernel(d, n):
    # R_d = A + Z B. Enclose both coefficients, with output scale Q.
    if n is None:
        return 0, 0, 0, 0
    w = 51*n+D   # j* = w/(50D)
    l, h = logs(w)[:2]
    x, y = log_bounds(n+D,D)
    u, v = U(d,w)
    g, j = series(d)[2:]
    t = D+n
    # a/2=173/400, alpha*=39/40, 1/g=2500/2501, c*=31/5000.
    num, den = Q*2500, S*t*2501
    return (num*(865*(39*t*u + 40*D*(g+l)) - 496*D*S)//(80000*den),
            num*(39*t*u + 40*D*(g-h+2*x))//(80*den),
            num*(865*(39*t*v + 40*D*(j+h)) - 496*D*S)//(80000*den) + 1,
            num*(39*t*v + 40*D*(j-l+2*y))//(80*den) + 1)

# Bernstein basis in (theta,z) on the unit square. Z and Z' at r=1-theta.
# Eight nonnegative polynomials: 1,Z,theta,theta Z,b,theta b Z,b^2 Z,theta b^2 Z'.
def basis(q):
    z = ZNUM[q][::-1]
    zp = tuple(5*(a-b) for a,b in zip(z,z[1:]))
    one = (100000,)
    forms = ((one,0,0), (z,0,0), (one,1,0), (z,1,0),
             (one,1,1), (z,2,1), (z,2,2), (zp,3,2))
    def entry(i, j, vals, a, b):
        # theta^a z^b times degree n Bernstein polynomial in theta.
        n = len(vals)-1
        h = sum(v*comb(n,k)*comb(8-n-a,i-a-k)
                for k,v in enumerate(vals) if k+a<=i)
        return h*(280//comb(8,i))*comb(j,b)*(2//comb(2,b))
    return [[[entry(i,j,*form) for form in forms] for j in range(3)] for i in range(9)]

def split(A, axis):
    if axis:
        return tuple(list(zip(*child)) for child in split(list(zip(*A)),0))
    left, right = [], []
    while A:
        scale = 1 << (len(A)-1)
        for out, row in ((left,A[0]),(right,A[-1])):
            out.append([[n*scale for n in v] for v in row])
        A = [[[x+y for x,y in zip(s,t)] for s,t in zip(a,b)] for a,b in zip(A,A[1:])]
    return left, right[::-1]

@cache
def vb(n):
    if n == 0 or n is None:
        return 0
    return Q*n*logs(50*n)[0]//(S*(D+n))

@cache
def terms(f):
    data = []
    for lo,hi in zip(MARKS,MARKS[1:]):
        # Lower J0 used for BOTH epsilon J0 and U J0 in the positive-C case.
        j = 0 if hi is None else Q*50*D//(51*hi+D)
        # 14/25 * U/(1+D) = 7/1275.
        lp = Q*log_bounds(1275*(D+lo),1275*lo+7*D)[1]//S+1
        lm = 0 if hi is None else Q*log_bounds(100*(D+hi),100*hi+D)[0]//S
        af = (series(f)[3] if lo==0 else logs(50*lo)[1]-U(f,50*lo)[0])
        # v B(v) lambda(v) is smallest at an endpoint, by the sign of lambda-1.
        data.append((3*j//2000,-lp-(j+99)//100,-lm,min(vb(lo),vb(hi)),
                     -(Q*(50*(D+lo)*af+D*S)//(S*50*(D+lo))+1)))
    return data

def leaf(d,f,tau,items,F):
    require(type(tau) is int and type(items) is list)
    atoms = []
    for i,n in items:
        require(type(i) is int and 0<=i<len(ANCHORS) and type(n) is int and n>0)
        atoms.append((ANCHORS[i],n))
    c0, c1 = H*H*Q*497//2000, 0
    for x,p in atoms:
        for y,q in atoms:
            _,_,a,b = kernel(d,x+y)
            c0 -= p*q*a
            c1 -= p*q*b
    c0 //= H*H
    c1 //= H*H
    c4 = (-H-tau)*Q//H
    vals = []
    for lo,hi,(eps,lp,lm,c6,c7) in zip(MARKS,MARKS[1:],terms(f)):
        end = hi if tau>=0 else lo
        x = 0 if end is None else tau*D*Q//(D+end)
        y = 0
        # The integral representation with W>=0 makes R_d(v+j) decreasing.
        if hi is not None:
            for j,n in atoms:
                a,b = kernel(d,hi+j)[:2]
                x += 2*n*a
                y += 2*n*b
        vals.append((eps+x//H,y//H,lp,lm,c6,c7))
    worst = Q
    for row in F:
        for a,b,c,e,g,h,i,j in row:
            require(a>0 and min(b,c,e,g,h,i,j)>=0)
            # Clear the 2g^2 denominator of theta*C and theta*d0.
            den = 2*2501**2
            a,b,c,e,g,h,i,j = (den*a,den*b,den*c,den*e,den*g,
                                den*h-2500**2*j,2*2500**2*i,2500**2*j)
            require(20*h <= 3*c)  # theta*C <= (3/20)*theta
            lower = (a*c0+b*c1+g*c4 +
                     min(c*v+e*w+h*(p if h>=0 else m)+i*y+j*z for v,w,p,m,y,z in vals))
            require(lower>0)
            worst = min(worst,lower//a)
    return 1,worst

def verify(tree, d, f, F):
    require(type(tree) is list and len(tree) in (2,3))
    if len(tree)==2:
        return leaf(d,f,*tree,F)
    axis, left, right = tree
    require(type(axis) is int and axis in (0,1))
    L,R = split(F,axis)
    n,x = verify(left,d,f,L)
    m,y = verify(right,d,f,R)
    return n+m,min(x,y)

def constants():
    a, z, c = F(173,200), F(74073,100000), F(31,5000)
    require(z*z/(2*(a+z)) < F(171,1000))
    require(F(171,1000)*(F(1,100)+F(1,39)) < c)
    require(F(3,2000)*sum(F(8**j,factorial(j)) for j in range(10)) > 1+z*F(101,100))
    for k in (0,z):
        m=(a+k)*F(39,40)*F(50,51)/2
        require(m>=k and m-k*F(60,100)>c)
    # gamma = G(8)-3log(2)-E1(8) and E1(8)>0.
    require(series(32)[3]-3*LOG2 < log_bounds(25,14)[0] < F(58,100)*S)

def main():
    constants()
    n,k,data=json.loads((Path(__file__).resolve().parents[1]/'l29tail.json').read_text('ascii'))
    require(type(n) is type(k) is int and (n,k)==(64,3))
    require(type(data) is list and len(data)==len(CUT4)-1)
    worst=Q
    leaves=0
    for d,f,trees in zip(CUT4,CUT4[1:],data):
        require(type(trees) is list and len(trees)==2)
        for q,tree in enumerate(trees):
            size,margin=verify(tree,d,f,basis(q))
            print("4*eta",d,f,"q",q,"leaves",size,"lower",margin,"/",Q,flush=True)
            worst=min(worst,margin)
            leaves+=size
        kernel.cache_clear()
        U.cache_clear()
    print("verified (7), leaves",leaves,"coefficients",leaves*27*(len(MARKS)-1),"lower",worst,"/",Q)

if __name__ == '__main__':
    main()
