"""One-dimensional growth bounds and ordered boundary profiles. Python 3, exact arithmetic."""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

FILES = {
    70: 'e6a0f14b5067253241bbbdb779fded809e580ea94a0d8e205d9802b43da1bc66',
    40: '8357330cfdc61cf3885b450bbf331d86a35d7197cc40e2d0652f95a2768e7a27',
    55: 'dc898c9f5322387853ea1c09c61114479c326b21a8712e7ac06653652670015c',
    25: '678ba369a23faa6b71acefbd879a8896aa43a5ee8c75398c8a6c8341a3898d3f',
}
# The multiplier of k is l/2000.
LS = {70: (4, 3, 2), 55: (12, 10, 8, 6, 5), 40: (12, 10, 8, 6, 5, 4, 3),
      25: (16, 12, 10, 8, 6, 5, 4)}
# The j-th row has beta = 6*j/1000 and a = CUTS[j-1]/10**6.
CUTS = [
    5711, 11228, 16639, 21972, 27249, 32476, 37666, 42823, 47951, 53055,
    58139, 63205, 68252, 73288, 78311, 83323, 88327, 93323, 98315, 103298,
    108279, 113256, 118228, 123201, 128172, 133143, 138116, 143090, 148062,
    153041, 158021, 163004, 167992,
]
KNOTS = [
    50844, 88467, 114670, 136283, 155190, 172315, 188140, 202967, 217014,
    230426, 243302, 255731, 267783, 279512, 290953, 302143, 313116, 323901,
    334516, 344977, 355302, 365510, 375616, 385629, 395559, 405414, 415207,
    424949, 434645, 444300, 453920, 463516, 473093, 474128, 482548, 520796,
    551845, 571023, 584202, 599628, 609039, 615881, 626731, 640142, 652664,
    664144, 670133, 676554, 680373, 688150, 698968, 706705, 715916, 723687,
    725752, 726781, 805565, 822339,
]
EXPECTED = [
    905854763, 3646582753, 8256839103, 14771456018, 23225617399,
    33654957901, 46095633473, 60584377078, 77158546494, 95856167208,
    116715972266, 139777440388, 165080832884, 192667230779, 222578570916,
    254857683246, 289548328269, 326695235391, 366344142310, 408541835258,
    453336191474, 500776221867, 550912116404, 603795290994, 659478436109,
    718015567753, 779462080696, 843874804398, 911312061028, 981833726786,
    1055501296639, 1132377951292, 1212528628668, 252707329, 254090121,
    255712476, 512369885, 516305706, 520436128, 524778440,
    527042018, 856556794, 861335842, 866340238, 871551856,
    874238178, 876992840, 879828179, 1269657760, 1281288500,
    1287378877, 1293505498, 1299909405, 1303126988, 1306350654,
]
N = 12
P = 10**7 * N
M = 10**14


def basis(knots, x):
    # Open B-spline basis of degree two.
    knots = [Q(0)]*2 + knots + [Q(1)]*2
    if x == 1:
        return [Q(0)]*(len(knots)-4)+[Q(1)]
    b = [Q(int(l <= x < h)) for l, h in zip(knots, knots[1:])]
    for k in (1, 2):
        c = []
        for i in range(len(b)-1):
            t = Q(0)
            if knots[i+k] > knots[i]:
                t += b[i]*(x-knots[i])/(knots[i+k]-knots[i])
            if knots[i+k+1] > knots[i+1]:
                t += b[i+1]*(knots[i+k+1]-x)/(knots[i+k+1]-knots[i+1])
            c.append(t)
        b = c
    assert min(b) >= 0 and sum(b) == 1
    return b


def spans(values):
    knots = list(map(Q, values))
    assert knots[0] == 0 and knots[-1] == 1
    for a, b in zip(knots, knots[1:]):
        assert a < b
        h = (b-a)/N
        for i in range(N):
            t = a+i*h
            x = t, t+h/2, t+h
            l, m, r = (basis(knots, z) for z in x)
            mid = [2*v-(u+w)/2 for u, v, w in zip(l, m, r)]
            assert min(mid) >= 0 and sum(mid) == 1
            yield x, (l, mid, r)


def dot(a, b):
    assert len(a) == len(b)
    return sum(u*v for u, v in zip(a, b) if u and v)


def upper(path, row):
    filename = (path/f'row{row}.json' if row in (70, 40) else
                Path(__file__).resolve().with_name(f'row{row}.json'))
    raw = filename.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == FILES[row]
    obj = json.loads(raw)
    assert Q(obj['m']) == Q(row, 100) and Q(obj['eps']) == Q(1, 20000)
    const = (1-Q(obj['m']))*Q(obj['eta'])
    columns = [c[0] for c in obj['C']]
    pu = list(spans(obj['ug']))
    pp = list(spans(obj['pg']))
    ls = LS[row]
    state = [[[0]*(3*len(pu)) for _ in range(3)] for _ in ls]
    widths = 0
    for p, bp in pp:
        width = (p[2]-p[0])*P
        assert width.denominator == 1
        width = int(width)
        widths += width
        bpc = [[dot(b, c) for c in columns] for b in bp]
        for j, (u, bu) in enumerate(pu):
            u2 = (u[0]**2, u[0]*u[2], u[2]**2)
            z = p[1]*u[1]
            for k in range(3):
                for i in range(3):
                    # Upper coefficient of Phi, lower coefficient of the tangent.
                    phi = dot(bu[i], bpc[k])/obj['scale'] + const
                    slope = ((1-2*z)*u[i]+p[k]*u2[i])/(1-z)**2
                    f = -((-M*phi)//1)
                    g = (M*slope)//1
                    for l, levels in zip(ls, state):
                        levels[k][3*j+i] += width*(2000*f-l*g)
        # At the next larger p only smaller or equal u indices are permitted.
        for levels in state:
            for a in levels:
                for i in range(len(a)-2, -1, -1):
                    a[i] = max(a[i], a[i+1])
    assert widths == P
    for l, levels in zip(ls, state):
        upper_sigma = Q(sum(a[0] for a in levels), 3*P*2000*M)
        sigma = Q(-((-upper_sigma*10**10)//1), 10**10)
        m = Q(row, 100)+Q(1, 20000)+Q(l, 1000)
        print(row, l, m, int(sigma*10**10))
        yield m, Q(0), sigma


def ln_bounds(v):
    assert 1 <= v <= 2
    z = (v-1)/(v+1)
    lo = 2*sum(z**j/j for j in range(1, 30, 2))
    return lo, lo+2*z**31/(31*(1-z*z))


def analytic(beta, a):
    """Truncated logarithm. Enclose its integral in closed form."""
    d = 10**20
    zl, zr = ln_bounds(1/(1-a))
    zl, zr = Q(zl*d//1, d), Q(-((-zr*d)//1), d)
    ll, lr = 1/(1+zr), 1/(1+zl)
    cl, cr = 1-lr, 1-ll
    bl, br = cl-lr*a, cr-ll*a
    t = beta/2
    assert 0 < t < cl <= cr < ll <= lr < 1 and bl > 0
    ul, ur = bl/(cr-t), br/(cl-t)
    assert 0 < a < ul <= ur < 1 and t < ll*a
    # Positive series of Li_2(a), then a geometric upper tail.
    li = sum(a**j/(j*j) for j in range(1, 25)) + a**25/(625*(1-a))
    val = ((t-ll)*zl + lr*li
           + (t-ll*a)*ln_bounds((1-a)/(1-ul))[0]
           + br*ln_bounds(ur/a)[1])
    num = -((-val*10**14)//1)
    assert num > 0
    print('analytic', beta, a, num)
    return 1-beta, Q(0), Q(num, 10**14)


def powers(v, m):
    # v^m = exp(m log v). Enclose the argument first.
    a, b = ln_bounds(v)
    den = 10**17
    x, y = Q(m*a*den//1, den), Q(-((-m*b*den)//1), den)
    assert 0 < x <= y < 1
    l = r = Q(1)
    c = d = Q(1)
    for j in range(1, 19):
        c *= x/j
        d *= y/j
        l += c
        r += d
    r += d*y/19/(1-y/20)
    return Q(l*den//1, den), Q(-((-r*den)//1), den)


def evaluate(rows):
    knots = [Q(x, 10**6) for x in KNOTS]
    assert len(knots) == len(rows)+1
    z = ln_bounds(Q(2))[0]
    u = lo = hi = knots[0]
    area = u*u/3
    h = Q(0)
    for x, y, (m, a, sigma) in zip(knots, knots[1:], rows):
        assert 0 < x < y and m > 0 and a >= 0 and sigma >= 0
        v = y/x
        l, r = powers(v, m)
        u += (1+a)*(y-x)
        area += (1+a)*lo*x*(v*v*l-1)/(2+m)
        h += sigma*hi*(r-1)/(m*x*z)
        lo *= v*l
        hi *= v*r
    assert u == Q(3684476801, 4006000000) < 1
    value = (area+(1-u)*lo)/(h+hi/knots[-1])
    print('endpoint', u, 'lower x 10^16', value*10**16//1)
    return value


def check(path):
    if not __debug__:
        raise RuntimeError('Assertions required')
    rows = [analytic(Q(6*j, 1000), Q(a, 10**6)) for j, a in enumerate(CUTS, 1)]
    rows.extend(r for tag in (70, 55, 40, 25) for r in upper(path, tag))
    assert len(rows) == 55 and len(CUTS) == 33
    assert [row[2]*(10**14 if i < 33 else 10**10)
            for i, row in enumerate(rows)] == EXPECTED
    rows.extend([(Q(2494, 10015), Q(1730, 2003), Q(0)),
                 (Q(1, 5), Q(7, 4), Q(0))])
    value = evaluate(rows)
    assert value*10**16//1 == 3960023296403324
    return value


if __name__ == '__main__':
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else
          Path('sharper-bounds/certificates/lower'))
