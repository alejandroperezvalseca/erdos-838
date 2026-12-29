"""Finite rational checks for Sections 1–4, conditional on the published checks.

Run margins.py separately for the three inputs from Section 1. The tail inputs
come from the independent tail check in the supplement. No interval libraries
or saved results are used here. All decimal constants are exact rationals.
"""
from fractions import Fraction as Q
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

A = Q(".865")
EPS = Q(".0015")
DELTA = Q(".0006")
M0 = Q(".2485")
G = Q("1.0004")
UNIT = Q(1, 10**6)
TAIL = Q(".00008467")
CUBIC = Q(".0049")
FLOORS = (324, 1587, 4129)


def exp_lower(x):
    assert x >= 0
    term = total = Q(1)
    for i in range(1, 121):
        term *= x / i
        total += term
    return total


def logs(r):
    """Enclose log(r) by powers of two and an atanh series on [1,2]."""
    def unit(t):
        z = (t - 1) / (t + 1)
        low = 2 * sum(z**i / i for i in range(1, 48, 2))
        return low, low + 2*z**49 / (49*(1-z*z))

    assert r >= 1
    n = 0
    while r > 2:
        n += 1
        r /= 2
    low, high = unit(r)
    p, q = unit(Q(2))
    return n*p + low, n*q + high


def quadrature():
    coeffs = [[0, 26299, 26299, 26299, 74073, 74073],
              [0, 22868, 22868, 50527, 74073, 74073]]
    for z in coeffs:
        # Power basis in 1-e, at the two endpoints of the parameter p.
        b = [sum(comb(5, i)*comb(5-i, k-i)*(-1)**(k-i)*Q(z[5-i], 100000)
                 for i in range(k+1)) for k in range(6)]
        assert sum(map(abs, b)) < 24 and sum(k*abs(b[k]) for k in range(6)) < 76
        # Section 3: Z is increasing, so use the right endpoint for Z and
        # the left endpoint for 1-r on each interval.
        assert z == sorted(z)
        for j in range(1, 101):
            r = Q(j, 100)
            Z = sum(comb(5, k)*Q(z[k], 100000)*r**k*(1-r)**(5-k) for k in range(6))
            assert Z**2*(1-r+Q(".01")) < Q(".09")*(A+Z)

    assert 24**2*2 < 34**2 and 76**2*2 < 108**2
    assert 2 + Q(69*53, 2) + 34*40 + Q(108*15, 2) < 4100
    h = Q(".36")
    freq = 4100*((1+72/(exp_lower(2*Q("3.14159")*Q("1.4")/h)-1))**3-1)
    cell = 2*h/(1-1/exp_lower(2*h))
    assert A*380000 + 30*6000 < 510000
    strips = 6*cell**3*(102*h+105)**2*510000/exp_lower(102*h)
    assert freq < 22*UNIT and strips < 20*UNIT
    print("Frequency and strip bounds, ceilings in billionths:",
          -(-freq*10**9 // 1), -(-strips*10**9 // 1))


def controls():
    assert Q(".7515")*Q(".004") > Q(".00262")
    assert FLOORS[0]*Q(".996") > 320 and min(FLOORS[1:])*Q(".996") > 1500
    assert 320*Q(39, 40) > 310*Q("1.0025")
    # Small positive weak controls, including the reserve at strong index 0 or 1.
    target = (555+310+1900)*UNIT
    assert target == Q(".002765")
    loss = (Q(".7515")+target+Q(".195")*(316+13*Q(".36"))/2
            + Q(".865")*Q("5.0001")*Q("36.9")/2 + 2*Q(".195")*Q("36.72"))
    assert loss == Q("126.139210925") < 128
    # The series through order 120 times a geometric factor bounds exp(x).
    x = Q(".155")*72
    assert x < 121 and exp_lower(x)*121/(121-x) < 100000
    assert (128+Q(".001"))/factorial(11) < 4*UNIT
    assert 555*UNIT + 310*UNIT - (128+Q(".001"))/factorial(11) > (551+310)*UNIT
    # In the transfer from 551 to 550 the loss increases with the extra.
    extra = 1500
    assert ((551+extra)*UNIT*(1-Q("1.5e-10")) - Q("1e-7") - Q("4e-10")
            > (550+extra)*UNIT)
    print("Control transfers checked assuming floors", *FLOORS)


def box():
    h = Q(".36")
    cell = h/(1-1/exp_lower(h))
    assert cell < Q("1.2")
    assert Q(".9")*Q(".999")/Q("2.1") > Q(".14")*Q("2.4")
    # Retain the alternative, more conservative numerical comparison as well.
    assert 2*cell**2 < Q("2.9")
    assert Q(".9")*Q(".999")**2/Q("2.1") > Q(".14")*Q("2.9")
    # 0.14(1-x)(29(1-x)-11) + x(29x-11)
    p = [Q(".14")*18, -Q(".14")*47-11, Q(".14")*29+29]
    assert p[2] > 0 and p[1]**2 < 4*p[0]*p[2]
    assert Q(".9")*(1000-310) > Q(".1")*Q("1.1")*310
    x = Q(".1")
    assert Q(".9")*exp_lower(x)*121/(121-x) < 1
    assert (550+100-42)*UNIT == Q(".000608") > DELTA
    assert (550+290-42)*UNIT == Q(".000798") > DELTA+Q(".00019")
    assert M0 > DELTA
    ell = Q(".000124")
    assert 1/exp_lower(Q(9)) < ell
    assert 2*ell*(1+EPS+Q(".741")*(Q("3.72")+3)) < EPS
    cost = ell*(1+Q(".045")*(Q("5.2")+Q(".7")+3))
    assert cost < EPS*(1-ell)
    assert cost + Q(".4325")*ell/9 < (1-ell)*Q(".00019")
    print("Box and face margins in millionths: 608 798")


def small_means():
    assert A*Q(".9875")*logs(Q(51))[1] < Q("3.4")
    assert Q(".0054") < Q(".56")*Q(".01")/Q("1.02")
    for left, right, ratio in [(0, ".4", ".966"), (".4", ".9", ".93"), (".9", "1", ".75")]:
        left, right, ratio = map(Q, (left, right, ratio))
        assert logs(1/(1-right/Q("1.02")))[0] > ratio*logs(1/(1-Q(".9946")*right))[1]
        for Z in (0, Q(".741")):
            bound = (((A+Z)*Q(".975") + (A-Z)*left)*ratio/2 - Q(".0062")/Q(".994"))/G
            assert bound > Q(".4") + Q(".30")*Z
    assert (A*Q(".975")/2/Q("1.02")-Q(".0062"))/G > Q(".4")


def bernstein(poly, left, right):
    """Coefficients after restriction of a power-basis polynomial to this interval."""
    n = len(poly)-1
    shifted = [(right-left)**k * sum(poly[j]*comb(j, k)*left**(j-k) for j in range(k, n+1))
               for k in range(n+1)]
    return [sum(shifted[j]*Q(comb(k, j), comb(n, j)) for j in range(k+1)) for k in range(n+1)]


def tail():
    small_means()
    assert CUBIC > DELTA+EPS and M0-Q(".0062") > DELTA+EPS
    assert Q(".171")*(Q(".01")+Q(1, 39)) < Q(".0062")
    assert EPS*(exp_lower(Q("1.5"))-1)/G > EPS+DELTA/Q(".19")
    assert TAIL < DELTA
    worst = Q(1)
    count = 0
    for i in range(149):
        low = Q(i, 200)
        high = min(Q(".741"), low+Q(1, 200))
        K = Q(".4")+Q(".3")*high
        t = min(1, Q("2.92")*high/(2*K))
        C = Q(".4")*(1-t)-Q("3.4")*(high/(2*K))**2/t
        assert 2*C*Q(".30") < 1+EPS

        def feasible(n):
            b = Q(n, 100000)
            return M0-(1+EPS)*b+C*b*b > DELTA and high*b <= Q(".15")

        lo, hi = 19000, 30000
        assert feasible(lo) and not feasible(hi)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if feasible(mid):
                lo = mid
            else:
                hi = mid
        assert feasible(lo) and not feasible(lo+1)
        b = Q(lo, 100000)
        v = b/G
        # Gains 1 and 3, with j* = eta/97.5 on [0,1.5].
        p = [TAIL-DELTA-EPS*b+(Q(".0062")-Q(".00171"))*v*v,
             -Q(".171")*v*v/Q("97.5")+EPS*v, EPS*v/2, EPS*v/6, 0]
        # Gain 2 at the lower endpoint of Z.
        factor = (A+low)*v*v/(2*Q("1.02"))
        for k, r in enumerate([1, -Q(1, 2), Q(1, 6), -Q(1, 24)]):
            p[k] += Q(".025")*r*factor
            p[k+1] -= Q(".01")*r*factor
        for j in range(24):
            coefficients = bernstein(p, Q(j, 16), Q(j+1, 16))
            worst = min(worst, *coefficients)
            count += len(coefficients)
    assert count == 149*24*5 and worst > 11*UNIT
    print("Tail coefficients:", count, "minimum in millionths rounded down:", worst // UNIT)


if __name__ == "__main__":
    quadrature()
    controls()
    box()
    tail()
    assert (Q(1, 4)-DELTA)/(1+EPS) == Q(2494, 10015)
    assert A/(1+EPS) == Q(1730, 2003)
    print("PASS: numerical estimates conditional on the inputs in README.md")
