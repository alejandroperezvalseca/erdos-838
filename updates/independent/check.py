"""Independent scalar checks for the update to S and SB. Python 3.9+."""
from fractions import Fraction as Q
from math import comb, factorial, isfinite
from hashlib import sha256
from pathlib import Path
import argparse
import json
import struct

if not __debug__:
    raise RuntimeError("Run without -O")

a, eps, m, delta = map(Q, ('.865', '.0015', '.2485', '.0006'))
g, c, zmax = map(Q, ('1.0004', '.0062', '.741'))
H, hx = Q(31,200), Q(9,25)
million = 10**6

def show(x):
    # Decimal floor, for display only.
    v = x * 10**15 // 1
    return '%d.%015d' % divmod(v, 10**15)

def exp_bounds(x):
    # Taylor with a geometric remainder. All arguments here have |x| <= 50.
    x = Q(x)
    if x < 0:
        l, h = exp_bounds(-x)
        return 1/h, 1/l
    assert x <= 50
    s = t = Q(1)
    for k in range(1,151):
        t *= x/k
        s += t
    return s, s+t*x/151/(1-x/152)

def log_bounds(x):
    x = Q(x)
    assert x >= 1
    if x > 2:
        l,h = log_bounds(x/2)
        u,v = log_bounds(2)
        return l+u,h+v
    y = (x-1)/(x+1)
    s = sum(2*y**i/i for i in range(1,61,2))
    return s,s+2*y**61/61/(1-y*y)

def bern(poly,l,r):
    # Restrict a power series (finite) to [l,r] and change basis.
    n = len(poly)-1
    d = [sum(poly[k]*comb(k,i)*l**(k-i) for k in range(i,n+1))
         *(r-l)**i/comb(n,i) for i in range(n+1)]
    return [sum(comb(j,i)*d[i] for i in range(j+1)) for j in range(n+1)]

def mul(p,q):
    b = [Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            b[i+j] += x*y
    return b

def power(row):
    return [Q(comb(5,k)*sum((-1)**(k-i)*comb(k,i)*row[i] for i in range(k+1)),100000)
            for k in range(6)]

def val(p,x):
    return sum(t*x**i for i,t in enumerate(p))

def derivative(p):
    return [i*p[i] for i in range(1,len(p))]

rows = [power(r) for r in ([0,26299,26299,26299,74073,74073],
                           [0,22868,22868,50527,74073,74073])]
def polynomial_checks():
    peak = 0
    for p in rows:
        # Coefficients in 1-e for the complex estimate.
        q = [(-1)**i * sum(comb(j,i)*p[j] for j in range(i,6)) for i in range(6)]
        assert sum(map(abs,q)) < 24 and sum(map(abs,derivative(q))) < 76
        dp = derivative(p)
        assert min(bern(dp,Q(0),Q(1))) >= 0 and val(p,1) < zmax
        pa = [a]+p[1:]
        for poly,bound in ((mul(p,[1,-2,1]),Q('.195')),
                           (mul(pa,[1,-2,1]),a),(mul(dp,[1,-3,3,-1]),Q('1.315'))):
            for i in range(64):
                assert max(bern(poly,Q(i,64),Q(i+1,64))) <= bound
        for i in range(100):
            z = val(p,Q(i+1,100))
            peak = max(peak,z*z*(1-Q(i,100))/(2*(a+z)))
    assert peak < Q('.045')
    print("S (10), face coefficient <=",show(peak)+ " + 1e-15")

def quadrature():
    beta = Q('1.4')
    assert sum((-1)**k*beta**(2*k)/factorial(2*k) for k in range(6)) > Q(1,6)
    assert 2*24**2 < 34**2 and 2*76**2 < 108**2
    assert 2+Q(69*53,2)+34*40+108*15//2 < 4100
    freq = 4100*((1+72/(exp_bounds(2*Q('3.14159')*beta/hx)[0]-1))**3-1)
    assert a*380000+30*6000 < 510000
    L = 102*hx
    tails = 6*(2*hx/(1-exp_bounds(-2*hx)[1]))**3*exp_bounds(-L)[1]*(L+105)**2*510000
    assert freq*million < 22 and tails*million < 20
    print("Frequency and strips, micro-units (upper bounds floored)",show(freq*million),show(tails*million))

def transfer():
    assert 1-Q(2620,751500) > Q('.996')
    for floor,gain in ((324,320),(1587,1500),(4129,1500)):
        assert floor*Q('.996') > gain
    assert 320*Q(39,40) > 310*Q('1.0025')
    assert (128+Q('.001'))/factorial(11) < Q(4,million)
    # The weak reduction at the corner must also carry 1900 units.
    target = Q(555+310+1900,million)
    C = Q('36.9')
    weak = (1-m+target + Q('.195')*(316+13*hx)/2
            + a*Q('5.0001')*C/2 + 2*Q('.195')*102*hx)
    assert weak == Q('126.139210925') < 128
    assert 555+310-4 == 551+310
    print("Weak-scale loss with strong reserve",show(weak))
    assert exp_bounds(72*H)[1] < 100000
    assert 100*exp_bounds(-119*H)[1] < Q('1e-6')
    assert exp_bounds(66*H)[1] < 100000
    assert 100*exp_bounds(8*H)[1] < 360 < 100*exp_bounds(9*H)[0]
    assert exp_bounds(138*H)[1] < 2000*million < exp_bounds(139*H)[0]
    assert 9*exp_bounds(6*H)[1] < Q('22.82')
    assert exp_bounds(-Q('.1'))[0] > Q('.9')
    assert 9*(1000-310) > Q('1.1')*310
    A,B = Q('1.14e-12'),Q('2.58e-11')
    d,e = Q('1.5e-10'),Q('4e-9')
    assert (1+2*A)*119*A+2*A <= d
    assert d+(1+2*A)*119*B+273*A+2*(A+B)+119*A*2*(A+B) <= e
    def loss(x,y,z):
        return x+a*(158*x+hx*y)+Q('1.482')*74*x+Q('4.006')*(74*x+Q('1.5')*z*(1+x))
    assert loss(d,e,2001*A) < Q('1e-7')
    h = 120*exp_bounds(-50)[1]
    assert loss(h,80*h,h) < Q('1e-14')
    assert Q(2051,million)*(1-d)*(1-h)-Q('1e-7')-Q('4e-10')-Q('1e-14') > Q(2050,million)
    assert hx/(1-exp_bounds(-hx)[1]) < Q('1.2')
    assert Q('.9')*Q('.999')/Q('2.1') > Q('.14')*Q('2.4')
    r = Q('.14')
    assert (47*r+11)**2 < 4*18*r*29*(1+r)
    assert 550+100-42 == 608 and 550+290-42 == 798
    u = Q('.000124')
    assert exp_bounds(-9)[1] < u
    assert log_bounds(Q(1600,39))[1] < Q('3.72')
    assert log_bounds(2)[1] < Q('.7')
    assert log_bounds(100)[1]+Q('.58')+Q('.01') < Q('5.2')
    assert 2*u*(1+eps+zmax*(Q('3.72')+3)) < eps
    c1 = u*(1+Q('.045')*Q('8.9'))
    assert eps*(1-u) > c1
    slack = (1-u)*Q('.00019') - c1 - a*u/18
    assert slack > 0
    print("Reserve left in face comparison",show(slack))

def tail_cubics():
    J = Q('3.43')
    coeff = []
    for i in range(32):
        l,r = Q(i,32),Q(i+1,32)
        y = max(val(p,1-l) for p in rows)
        chi = y*y/(2*(a+y))
        for p in rows:
            z = val(p,r)
            assert a-z >= chi
            d = min(bern(derivative(p),l,r))
            intercept = (a-z)*(J-1-Q(1,40))-2*chi*(Q('1.65')/J+Q('.026'))
            assert intercept > 0 and d >= 0
            for j in range(16):
                coeff.extend(bern([m,-1,intercept/2,d*J/2],(1-l)*j/16,(1-l)*(j+1)/16))
    assert len(coeff)==4096 and min(coeff)>Q('.0049')>delta+eps
    assert m-c > delta+eps and eps*exp_bounds(8)[0] > 1+zmax*Q('1.01')
    print("S §3.1 coefficients",len(coeff),"minimum",show(min(coeff)))

def K(z):
    return Q('.4')+Q('.3')*z

def kernel():
    assert 1-Q(14,25)*Q('.01')/Q('1.02') <= Q('.9946')
    for z in (Q(0),zmax):
        assert ((Q('.975')*(a+z)+a-z)*log_bounds(51)[1]/2-c)/g < Q('3.4')
        assert (Q('.975')*(a+z)/Q('2.04')-c)/g > Q('.4')
        for lo,hi,bound in (('0','.4','.966'),('.4','.9','.93'),('.9','1','.75')):
            l,r,d = map(Q,(lo,hi,bound))
            assert log_bounds(1/(1-r/Q('1.02')))[0] > d*log_bounds(1/(1-r*Q('.9946')))[1]
            assert ((Q('.975')*(a+z)+(a-z)*l)*d/2-c/Q('.994'))/g > K(z)
    assert c > Q('.171')*(Q('.01')+Q(1,39))
    assert zmax**2/(2*(a+zmax)) < Q('.171')
    assert Q('.00008467')-delta+eps*((exp_bounds(Q('1.5'))[0]-1)/g-1)*Q('.19') > 0

def join():
    kernel()
    results = []
    for j in range(149):
        l,z = Q(j,200),min(Q(j+1,200),zmax)
        t = min(Q(1),Q('2.92')*z/(2*K(z)))
        coef = Q('.4')*(1-t)-Q('3.4')*(z/(2*K(z)))**2/t
        assert max(0,coef)*Q('.6') < 1+eps
        def ok(i):
            b = Q(i,100000)
            return z*b <= Q('.15') and m-(1+eps)*b+coef*b*b > delta
        low,high = 19000,30001
        assert ok(low)
        while high-low>1:
            mid = (low+high)//2
            if ok(mid):
                low = mid
            else:
                high = mid
        assert ok(low) and (low==30000 or not ok(low+1))
        b = Q(low,100000)
        # Large-mean lower polynomial in eta, unscaled.
        d = mul([Q('.025'),-Q('.01')],[1,-Q(1,2),Q(1,6),-Q(1,24)])
        assert min(bern(d,Q(0),Q('1.5'))) >= 0
        p = [x*(a+l)/Q('2.04') for x in d]
        p[0] += c-Q('.00171')
        p[1] -= Q('.171')/Q('97.5')
        p = [x*(b/g)**2 for x in p]
        p[0] += Q('.00008467')-delta-eps*b
        for i in range(1,4):
            p[i] += eps*b/(g*factorial(i))
        # Compare with the factored expression at five points (degree four).
        for eta in (Q(0),Q(1,8),Q(1,2),Q(1),Q(3,2)):
            ct = 1-eta/2+eta**2/6-eta**3/24
            linear = eps*((eta+eta**2/2+eta**3/6)/g-1)
            quad = (c-Q('.171')*(Q('.01')+eta/Q('97.5'))
                    +(a+l)*(Q('.025')-Q('.01')*eta)*ct/Q('2.04'))
            assert val(p,eta)==Q('.00008467')-delta+linear*b+quad*(b/g)**2
        for k in range(24):
            for index,x in enumerate(bern(p,Q(k,16),Q(k+1,16))):
                results.append((x,j,k,index,low))
    x,j,k,index,b = min(results)
    assert len(results)==17880 and x>Q('11e-6')
    print("Join",len(results),"minimum",show(x),"Z,eta,coefficient (zero-based)",j,k,index,"b*1e5",b)
    print("b*1e5 range",min(r[-1] for r in results),max(r[-1] for r in results))

def bridge():
    assert (Q(1,4)-delta)/(1+eps)==Q(2494,10015)
    assert a/(1+eps)==Q(1730,2003)
    scale = 10**23
    knots = [384851315781,590173790123,715648891795,721006739045,802827457964,819617795544]
    data = [(14001,20000,0,Q(77950485925286167,3000000000000000000),134893226985284649639097),
            (8001,20000,0,Q(5331998405564551,60000000000000000),108017027014201381267826),
            (2001,20000,0,Q(183741979280013399,1000000000000000000),100074653265195158674450),
            (2494,10015,Q(1730,2003),0,102712967282269032015910),
            (1,5,Q(7,4),0,100414824214016081752769)]
    u = wl = wh = Q(knots[0],10**12)
    I,h = u*u/3,Q(0)
    ln2 = log_bounds(2)[0]
    for x,y,(i,j,aa,sigma,k) in zip(knots,knots[1:],data):
        assert 0 < x < y < 10**12
        v = Q(y,x)
        left = v.denominator**i
        right = scale**j * v.numerator**i
        assert k**j*left <= right < (k+1)**j*left
        x,y = Q(x,10**12),Q(y,10**12)
        mm,rl,rh = Q(i,j),Q(k,scale),Q(k+1,scale)
        u += (1+aa)*(y-x)
        I += (1+aa)*wl*x*(v*v*rl-1)/(2+mm)
        h += sigma*wh*(rh-1)/(mm*x*ln2)
        wl *= v*rl
        wh *= v*rh
    assert u == Q(1842098619006797,2003000000000000) < 1
    quotient = (I+(1-u)*wl)/(h+wh/y)
    assert 39504034506101266040 < 10**20*quotient < 39504034506101266041
    assert quotient > Q('.39504')
    print("u",u,"floor(1e20 Q)",quotient*10**20//1)

def upper():
    mass = Q(287999999999678267548548442669,288000000000000000000000000000)
    cost = Q(1148773682907206602322439015979,2592000000000000000000000000000)
    assert 0 < mass < 1 and 0 < cost < Q('.443199724') < Q('.44320')
    moment = (cost+mass-1)*2*10**14*2880**2
    assert moment==735215157058759046566 and (mass*2880*10**14*10**12).denominator==1
    print("Implied schedule moment",moment,"slack to target",show(Q('.443199724')-cost))

def witness(path):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == 'f51dc3aa2ea1313c2041f0eb6971007c0fb2799087f02b606bbc8bc73d2d6f74'
    a1,a2,trees = json.loads(raw)
    assert (a1,a2,len(trees))==(64,3,6)
    def leaves(node):
        if len(node)==3:
            assert node[0] in (0,1)
            return leaves(node[1])+leaves(node[2])
        xi,atoms = node
        assert type(xi)==int
        assert all(type(i)==type(w)==int and 0<=i<=64 and w>0 for i,w in atoms)
        return 1
    assert all(len(t)==2 for t in trees)
    n = sum(leaves(t) for pair in trees for t in pair)
    assert n==642 and n*9*3*(23*64+2)==25550316
    print("S §3.4 witness digest and structure only:",n,"leaves")

def group(i,den):
    # Determine the group dimensions independently from S §§7,8,12.
    if not i:
        return 1,28
    lo,hi = [100*x for x in exp_bounds((i-120)*H)]
    def lt(bound):
        assert hi<Q(bound) or lo>=Q(bound)
        return hi<Q(bound)
    if lt('.03'):
        n = 2
    elif lt(3):
        n = 4
    else:
        n = 2
        for v in map(Q,('10.4','5.2','2.6','1.3','.65','.28')):
            # Interior iff s*(1-u0) < v < min(s*g,22.82).
            if den==1 and i>120 and not lt(40*v):
                continue
            if not lt(den*v):
                assert lo > den*v
                n += 1
    if den==40:
        return n,56
    for limit,k in (('.008',28),('.04',32),('.25',40),('1.6',40),(4,36),(21,32)):
        if lt(limit):
            return n,k
    return n,(40 if i<=120 else 32)

def tables(path):
    repaired = {73:[51],74:[50,51,52,53],75:[55]}
    js = list(range(146))
    expected = [(i,1) for i in range(135)] + [(i,40) for i in range(121,125)]
    for phase,groups in [('primary',expected),('supplement',[(i,1) for i in repaired])]:
        for ext in ('.bin','.json'):
            assert {x.stem for x in (path/phase).glob('s*-g*'+ext)} == {
                's%03d-g%02d'%(i,d) for i,d in groups}
    def read(phase,i,den,n,k,indices):
        stem = path/phase/('s%03d-g%02d'%(i,den))
        raw = stem.with_suffix('.bin').read_bytes()
        record = json.loads(stem.with_suffix('.json').read_bytes())
        if 'meta' in record:
            data = record['meta']
            assert (data['s'],data['den'],data['t'],data['shape'])==(i,den,indices,[n,len(indices),k+1])
            digest = record['out']
            minima = record['min']['minima']
        else:
            assert [record[key] for key in ('i','g','js','n','k')]==[i,den,indices,n,k]
            digest = record['salida']
            minima = record['minima']
        assert sha256(raw).hexdigest()==digest
        assert len(raw)==8*n*len(indices)*(k+1) and len(minima)==len(indices)
        values = [x for x, in struct.iter_unpack('<d',raw)]
        assert all(map(isfinite,values))
        for jj,j in enumerate(indices):
            debit = (634,704,2500,2620)[2*(i<=1)+(j==0)]
            subset = [values[(u*len(indices)+jj)*(k+1)+v] for u in range(n) for v in range(k+1)]
            entry = minima[jj]
            if 'meta' not in record:
                assert entry[0]==j and entry[-1]==debit
                entry = entry[1:-1]
            u,v,hxval = entry
            assert 0<=u<n and 0<=v<=k
            assert min(subset)==subset[u*(k+1)+v]==float.fromhex(hxval)
            yield j,subset,Q(min(subset))*million-debit
    floors = [[] for _ in range(3)]
    ctrl = pairs = count = fixed = 0
    failed = []
    rest = []
    for i,den in expected:
        n,k = group(i,den)
        ctrl += n
        pairs += n*146
        extra = {}
        if den==1 and i in repaired:
            assert (n,k)==(4,40)
            extra = {j:(s,x) for j,s,x in read('supplement',i,den,n,k,repaired[i])}
        for j,s,x in read('primary',i,den,n,k,js):
            count += len(s)
            klass = 2 if den==40 else 0 if j==0 else 1 if j>=68 else None
            if j in extra:
                assert klass is None
                new,y = extra[j]
                assert all(y0>=x0 for x0,y0 in zip(s,new))
                assert [u for u,f in enumerate(s) if Q(f)*million<=634]==[8]
                assert x<=0<y
                failed.append((i,j))
                fixed += len(s)
                x = y
            assert x>0
            rest.append((x,i,j))
            if klass is not None:
                floors[klass].append((x,i,j))
    assert failed==[(i,j) for i,jj in repaired.items() for j in jj]
    assert (ctrl,pairs,count,fixed)==(493,71978,2621138,984)
    assert min(rest)[1:]==(73,50) and min(rest)[0]>Q('4.991871802')
    print(path.name,ctrl,pairs,count,fixed,"overall micro excess",show(min(rest)[0]))
    for ss,floor in zip(floors,(324,1587,4129)):
        x,i,j = min(ss)
        assert x//1==floor
        print("  floor",floor,"excess",show(x),"at",i,j)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--witness',type=Path)
    parser.add_argument('--tables',type=Path,action='append',default=[])
    args = parser.parse_args()
    polynomial_checks()
    quadrature()
    transfer()
    tail_cubics()
    join()
    bridge()
    upper()
    if args.witness:
        witness(args.witness)
    for path in args.tables:
        tables(path)
    print("PASS for requested inputs. S §3.4 margin and row validity are assumptions.")
