"""Check the boundary estimates by Bernstein subdivision and integrate K."""
from fractions import Fraction as Q
from itertools import islice
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
PREVIOUS = runpy.run_path(str(ROOT/'logarithm/independent/check.py'))
require = PREVIOUS['require']
KNOTS = [
    54706, 96306, 126658, 152796, 176768, 199526, 221617, 243406,
    265160, 287093, 309390, 332222, 355752, 380148, 405584, 432247,
    460345, 473370, 481213, 520271, 552094, 571334, 584755, 598953,
    611016, 616241, 626996, 640852, 653256, 662689, 670564, 679709,
    680847, 687775, 702759, 704695, 709515, 712598, 719967, 726715,
    732820, 738349, 743364, 747970, 754513, 761175, 767909, 774693,
    781532, 788472, 795619, 796334, 798890, 801374, 803758, 806033,
    808190, 810220, 812110, 813850, 815427, 816828, 818038, 819043,
    819629, 820644,
]
EXPECTED = [
    1742439382, 7149710068, 16513181032, 30155914469,
    48437090196, 71757191519, 100564109724, 135360362533,
    176711670683, 225257199848, 281721856995, 346931137526,
    421829161148, 507500723019, 605198440198, 716376417641,
    842732330115,
]
SCALED = [
    668322207475, 622687527766, 548520182046, 481383491197,
    421372092180, 367622583890, 319442255938, 265020222636,
    206747573619, 156111647423, 113519496761, 78644407000,
    51074941066, 29942849628,
]


def moment_rows():
    for j, target in enumerate(EXPECTED, 1):
        z = Q(25*j, 3032-80*j)
        den = 1+Q(16, 5)*z
        beta = Q(758, 625)*z/den
        require(beta == Q(j, 100) and 0 < z <= 1)
        # Consecutive partial sums bound the alternating series.
        term = total = z*z/4
        for i in range(3, 26):
            term *= -z*(i-1)/(i*i)
            total += term
        require(target-1 < total*10**14/den < (total-term)*10**14/den <= target)
        print('moment', beta, z, target)
        yield 1-beta, 0, Q(target, 10**14)


def split(row, t):
    """de Casteljau subdivision, both children in increasing order."""
    l, r = [], []
    while row:
        l.append(row[0])
        r.append(row[-1])
        row = [(1-t)*a+t*b for a, b in zip(row, row[1:])]
    return l, r[::-1]


def penalty(coeff, t, q):
    # Restrict D to [(1-t)/2, (1+t)/2] and multiply by z^2.
    D = [Q(86500-c, 100000) for c in reversed(coeff)]
    _, right = split(D, (1-t)/2)
    D, _ = split(right, 2*t/(1+t))
    row = [Q(0), Q(0)]+[d*Q((i+1)*(i+2), 42) for i, d in enumerate(D)]
    half = split(row, Q(1, 2))
    for segment in half:
        require(all(0 <= a <= b and c-b > b-a
                    for a, b, c in zip(segment, segment[1:], segment[2:])))
    require(7*(row[1]-row[0]) < q < 7*(row[-1]-row[-2]))
    lo = Q(0)
    # Discard one half using the derivative of the Bernstein segment.
    for j in range(1, 29):
        l, r = split(row, Q(1, 2))
        if (r[1]-r[0])*7*2**j < q:
            lo += Q(1, 2**j)
            row = r
        else:
            row = l
    hi = lo+Q(1, 2**28)
    require((row[1]-row[0])*7*2**28 <= q <= (row[7]-row[6])*7*2**28)
    return q*hi-row[0]


def boundary_rows():
    slopes = [9771, 8978, 7994, 7101, 6297, 5573, 4922, 4237,
              3681, 3145, 2637, 2159, 1713, 1293]
    require(len(SCALED) == len(slopes) == 14)
    for i, s in enumerate(slopes):
        t = min(Q(18+i, 25), Q(1))
        q = Q(s, 100000)
        p0 = penalty([0, 26299, 26299, 26299, 74073, 74073], t, q)
        p1 = penalty([0, 22868, 22868, 50527, 74073, 74073], t, q)
        require(0 < q < Q(173, 200) and min(p0, p1) >= 0)
        cost = t*Q(5, 2003)*(200*p0+129*p1+329*50*q*q/173)
        m = (2479+15*t)/(10015*t)
        a = (1730-2000*q)*t/2003
        target = SCALED[i]
        require(target-1 < cost*10**14 <= target)
        print('scaled', t, q, m, a, target)
        yield m, a, Q(target, 10**14)
    slopes = [2297, 2141, 1902, 1672, 1452, 1244, 1048, 865,
              697, 544, 408, 289, 188, 117, 45]
    for j, s in zip([*range(160, 29, -10), 25], slopes):
        m, x = Q(j, 1000), Q(s, 100000)
        require(Q(1, 40) <= m and 0 <= 2*x < 1)
        w = Q(33, 100)/m
        a, sigma = w*(1-2*x), Q(329, 200)*w*x*x
        print('plain', m, x, a, sigma)
        yield m, a, sigma


def main():
    mu = Q(246, 625)
    require(sum(Q(1, i*i) for i in range(1, 201))+Q(1, 200) < Q(329, 200))
    require((1-mu)*Q(329, 200)+mu*(Q(11, 9999)+Q(1, 200)) < 1)
    require(Q(3, 4)-Q(9, 25)*Q(11, 10)+Q(3, 100) < mu*Q(49, 50))
    require(Q(392373761, 10**9) < mu)  # independent grid in The mean mark
    # Retain exactly the first 19 profiles in the previous order.
    profiles = islice(PREVIOUS['profile_rows'](), 19)
    rows = [*moment_rows(), *profiles, *boundary_rows()]
    nodes = [Q(n, 10**6) for n in KNOTS]
    require(len(rows)+1 == len(nodes) == 66)
    ln2 = sum(Q(1, j*2**j) for j in range(1, 100))
    end = nodes[0]
    area = end**2/3
    low = high = K = Q(1)
    for (m, a, sigma), x, y in zip(rows, nodes, nodes[1:]):
        require(0 < x < y <= 2*x and m > 0 and a >= 0 and sigma >= 0)
        L, U = PREVIOUS['PROFILE']['root_bounds'](y/x, m)
        require(1 < L <= U)
        end += (1+a)*(y-x)
        area += low*(1+a)*(y*y*L-x*x)/(2+m)
        K += high*(1+sigma/(m*ln2))*(U-1)
        low *= L
        high *= U
    require(end == Q(720490720588975737, 729092000000000000) < 1)
    bound = (area+(1-end)*nodes[-1]*low)/K
    print('endpoint', end, 'lower x 10^20', bound*10**20//1)
    require(bound*10**20//1 == 39683722243380076317)
    require(bound >= Q(3968372224337999, 10**16) > Q(39683, 100000))


if __name__ == '__main__':
    main()
