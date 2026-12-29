"""Independent checks for the truncated logarithm and the final bound."""
from fractions import Fraction as Q
import hashlib
from itertools import accumulate
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parents[1]
PROFILE = runpy.run_path(str(HERE.parent / 'profiles/independent/check.py'))
require = PROFILE['require']
DATA = HERE.parent / 'sharper-bounds/certificates/lower'
DIGESTS = {
    70: 'e6a0f14b5067253241bbbdb779fded809e580ea94a0d8e205d9802b43da1bc66',
    55: 'dc898c9f5322387853ea1c09c61114479c326b21a8712e7ac06653652670015c',
    40: '8357330cfdc61cf3885b450bbf331d86a35d7197cc40e2d0652f95a2768e7a27',
    25: '678ba369a23faa6b71acefbd879a8896aa43a5ee8c75398c8a6c8341a3898d3f',
}

CUTS = [
    5711, 11228, 16639, 21972, 27249, 32476,
    37666, 42823, 47951, 53055, 58139, 63205,
    68252, 73288, 78311, 83323, 88327, 93323,
    98315, 103298, 108279, 113256, 118228, 123201,
    128172, 133143, 138116, 143090, 148062, 153041,
    158021, 163004, 167992,
]
KNOTS = [
    50844, 88467, 114670, 136283, 155190, 172315,
    188140, 202967, 217014, 230426, 243302, 255731,
    267783, 279512, 290953, 302143, 313116, 323901,
    334516, 344977, 355302, 365510, 375616, 385629,
    395559, 405414, 415207, 424949, 434645, 444300,
    453920, 463516, 473093, 474128, 482548, 520796,
    551845, 571023, 584202, 599628, 609039, 615881,
    626731, 640142, 652664, 664144, 670133, 676554,
    680373, 688150, 698968, 706705, 715916, 723687,
    725752, 726781, 805565, 822339,
]
ANALYTIC = [
    905854763, 3646582753, 8256839103, 14771456018, 23225617399, 33654957901,
    46095633473, 60584377078, 77158546494, 95856167208, 116715972266, 139777440388,
    165080832884, 192667230779, 222578570916, 254857683246, 289548328269, 326695235391,
    366344142310, 408541835258, 453336191474, 500776221867, 550912116404, 603795290994,
    659478436109, 718015567753, 779462080696, 843874804398, 911312061028, 981833726786,
    1055501296639, 1132377951292, 1212528628668,
]
PROFILES = {
    70: [
        (4, 252707329),
        (3, 254090121),
        (2, 255712476),
    ],
    55: [
        (12, 512369885),
        (10, 516305706),
        (8, 520436128),
        (6, 524778440),
        (5, 527042018),
    ],
    40: [
        (12, 856556794),
        (10, 861335842),
        (8, 866340238),
        (6, 871551856),
        (5, 874238178),
        (4, 876992840),
        (3, 879828179),
    ],
    25: [
        (16, 1269657760),
        (12, 1281288500),
        (10, 1287378877),
        (8, 1293505498),
        (6, 1299909405),
        (5, 1303126988),
        (4, 1306350654),
    ],
}


def series(x, degree=1):
    """Enclose -log(1-x) or Li_2(x) by 64 terms and a geometric tail."""
    require(0 < x < Q(1, 3))
    total = sum(x**j / j**degree for j in range(1, 65))
    tail = x**65 / (65**degree * (1-x))
    unit = 10**32
    return Q(total*unit//1, unit), Q(-((-(total+tail)*unit)//1), unit)


def analytic_rows():
    require(len(CUTS) == len(ANALYTIC) == 33)
    for j, (cut, target) in enumerate(zip(CUTS, ANALYTIC), 1):
        a, t = Q(cut, 10**6), Q(3*j, 1000)
        z0, z1 = series(a)
        l0, l1 = 1/(1+z1), 1/(1+z0)
        b0, b1 = 1-(1+a)*l1, 1-(1+a)*l0
        d0, d1 = 1-l1-t, 1-l0-t
        require(a < z0 <= z1 < 1 and 0 < t < a*l0 and d0 > 0)
        u0, u1 = b0/d1, b1/d0
        require(a < u0 <= u1 < 1)
        # Regroup the two logarithms at the stationary point U:
        # lambda Li2(a) - (1-a) lambda z
        # + (lambda a-t) log(1-U) + b log(U/a).
        li0, li1 = series(a, 2)
        lo = (l0*li0 - (1-a)*l1*z1 - (l1*a-t)*series(u1)[1]
              + b0*series(1-a/u0)[0])
        hi = (l1*li1 - (1-a)*l0*z0 - (l0*a-t)*series(u0)[0]
              + b1*series(1-a/u1)[1])
        require(target-1 < lo*10**14 <= hi*10**14 <= target)
        print('analytic', 2*t, a, target)
        yield 1-2*t, 0, Q(target, 10**14)


def profile_rows():
    for tag in (70, 55, 40, 25):
        path = (DATA if tag in (70, 40) else HERE) / f'row{tag}.json'
        raw = path.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == DIGESTS[tag])
        m, data = Q(tag, 100), json.loads(raw)
        require(Q(data['m']) == m and Q(data['eps']) == Q(data['eta']) == Q(1, 20000))
        # Same blossom and reverse traversal as in Entry profiles.
        tables = list(PROFILE['tensor'](data, m))
        for ell, target in PROFILES[tag]:
            states = [[0]*180 for _ in range(3)]
            for k, width, row in tables:
                states[k] = list(accumulate(
                    (b + width*(2000*f-ell*g) for b, (f, g) in zip(states[k], row)), max))
            bound = Q(sum(x[-1] for x in states), 3*120000000*2000*10**14)
            require(target-1 < bound*10**10 <= target)
            exponent = m + Q(1+20*ell, 20000)
            print(tag, ell, exponent, target)
            yield exponent, 0, Q(target, 10**10)


def main():
    rows = [*analytic_rows(), *profile_rows(), (Q(2494, 10015), Q(1730, 2003), 0),
            (Q(1, 5), Q(7, 4), 0)]
    nodes = [Q(n, 10**6) for n in KNOTS]
    require(len(rows)+1 == len(nodes) == 58)
    ln2 = sum(Q(1, j*2**j) for j in range(1, 100))
    end = nodes[0]
    area = end**2/3
    # Integrate K directly, bounding W/rho on both sides.
    low = high = K = Q(1)
    for (m, a, sigma), x, y in zip(rows, nodes, nodes[1:]):
        require(0 < x < y <= 2*x and m > 0 and a >= 0 and sigma >= 0)
        L, U = PROFILE['root_bounds'](y/x, m)
        require(1 < L <= U)
        end += (1+a)*(y-x)
        area += low*(1+a)*(y*y*L-x*x)/(2+m)
        K += high*(1+sigma/(m*ln2))*(U-1)
        low *= L
        high *= U
    require(end == Q(3684476801, 4006000000) < 1)
    bound = (area+(1-end)*nodes[-1]*low)/K
    print('endpoint', end, 'lower x 10^20', bound*10**20//1)
    require(bound >= Q(3960023296403324, 10**16) > Q(396, 1000))


if __name__ == '__main__':
    main()
