"""Independent entry-profile check. Run from the repository root with Python 3."""
import hashlib
import json
from fractions import Fraction as Q
from itertools import accumulate
from pathlib import Path

DATA = Path('sharper-bounds/certificates/lower')
ROWS = [
    (70, 'e6a0f14b5067253241bbbdb779fded809e580ea94a0d8e205d9802b43da1bc66',
     [(26,231767536),(6,250497042),(4,252707329),(2,255712476),(1,257611803)]),
    (40, '8357330cfdc61cf3885b450bbf331d86a35d7197cc40e2d0652f95a2768e7a27',
     [(16,847593343),(10,861335842),(6,871551856),(3,879828179),(1,885677468)]),
    (10, '70254d576b706f9795b5e0086780b654deb7d32acae3436fcba5d0478f180027',
     [(30,1724793074)])
]
KNOTS = [380303,400487,434871,504242,563373,586604,615750,
         647546,671598,689999,708594,724877,804768,821521]
GRID = 10**14


def require(ok):
    if not ok:
        raise ArithmeticError('certificate mismatch')


def cells(raw):
    """Blossom of a quadratic spline on each small interval."""
    grid = list(map(Q,raw))
    t = [grid[0]]*2 + grid + [grid[-1]]*2
    for i,(l,r) in enumerate(zip(grid,grid[1:])):
        span = i+2
        for j in range(12):
            b = l + (r-l)*j/12
            c = l + (r-l)*(j+1)/12
            basis = []
            for x,y in [(b,b),(b,c),(c,c)]:
                # Two de Boor stages, using x then y as the two arguments.
                u = (x-t[span-1])/(t[span+1]-t[span-1])
                v = (x-t[span])/(t[span+2]-t[span])
                w = (y-t[span])/(t[span+1]-t[span])
                weights = [(1-u)*(1-w), u*(1-w)+(1-v)*w, v*w]
                require(sum(weights)==1 and min(weights)>=0)
                basis.append((i,weights,(x+y)/2,x*y))
            yield (c-b,basis)


def tensor(data,m):
    offset = (1-m)/ (2000 if m==Q(1,10) else 20000)
    C = [row[0] for row in data['C']]
    P,U = list(cells(data['pg'])),list(cells(data['ug']))
    require(len(P)==36 and len(U)==60)
    for dp,ps in reversed(P):
        width = dp*120000000
        require(width.denominator==1)
        for k,(i,pw,p,_) in enumerate(ps):
            column = [sum(a*row[i+j] for j,a in enumerate(pw))/data['scale']
                      for row in C]
            line = []
            for _,us in U:
                z = ps[1][2]*us[1][2]
                for h,uw,u,uu in us:
                    phi = offset + sum(a*column[h+j] for j,a in enumerate(uw))
                    tangent = ((1-2*z)*u+p*uu)/(1-z)**2
                    line.append((-((-phi*GRID)//1), (tangent*GRID)//1))
            yield k,int(width),line


def certified_rows():
    for tag,digest,claims in ROWS:
        raw = (DATA/f'row{tag}.json').read_bytes()
        require(hashlib.sha256(raw).hexdigest()==digest)
        data = json.loads(raw)
        m = Q(tag,100)
        require(Q(data['m'])==m)
        tables = list(tensor(data,m))
        for ell,target in claims:
            # Traverse p from right to left. At state r the next u-index
            # can be any integer up to and including r.
            best = [[0]*180 for _ in range(3)]
            for k,width,line in tables:
                best[k] = list(accumulate(
                    (b+width*(2000*f-ell*g) for b,(f,g) in zip(best[k],line)), max))
            avg = Q(sum(vector[-1] for vector in best),3*120000000*2000*GRID)
            require(target-1 < avg*10**10 <= target)
            exponent = m+Q(1+20*ell,20000)
            print(tag,ell,exponent,target)
            yield exponent,0,Q(target,10**10)
    yield Q(2494,10015),Q(1730,2003),0
    yield Q(1,5),Q(7,4),0


def root_bounds(v,m):
    # Start with the bracket [1,2]. Integer powers
    # decide both inequalities. Fixed-point products round outwards.
    scale = 10**23
    unit = 10**40

    def power(x,n,up):
        a,b = x.numerator,x.denominator
        base = (a*unit+up*(b-1))//b
        z = unit
        while n:
            if n%2:
                z = (z*base+up*(unit-1))//unit
            n //= 2
            base = (base*base+up*(unit-1))//unit
        return z

    lo,hi = scale,2*scale
    a,b = m.numerator,m.denominator
    lower,upper = power(v,a,0),power(v,a,1)
    while hi-lo>1:
        mid = (lo+hi)//2
        if power(Q(mid,scale),b,1) <= lower:
            lo = mid
        else:
            hi = mid
    L,U = Q(lo,scale),Q(hi,scale)
    require(power(L,b,1)<=lower and upper<=power(U,b,0))
    return L,U


def main():
    rows = list(certified_rows())
    nodes = [Q(n,10**6) for n in KNOTS]
    require(len(rows)+1==len(nodes))
    log2 = sum(Q(2,j*3**j) for j in range(1,60,2))
    endpoint = nodes[0]
    area = endpoint**2/3
    # Track W/rho directly and integrate K' rather than H'.
    low = high = K = Q(1)
    for (m,a,sigma),x,y in zip(rows,nodes,nodes[1:]):
        L,U = root_bounds(y/x,m)
        require(0<x<y and L>1)
        endpoint += (1+a)*(y-x)
        area += low*(1+a)*(y*y*L-x*x)/(2+m)
        K += high*(1+sigma/(m*log2))*(U-1)
        low *= L
        high *= U
    require(endpoint==Q(1473953157,1602400000)<1)
    bound = (area+(1-endpoint)*nodes[-1]*low)/K
    print('endpoint',endpoint,'lower x 10^20',bound*10**20//1)
    require(bound>=Q(3951126253039397,10**16)>Q(39511,100000))


if __name__=='__main__':
    main()
