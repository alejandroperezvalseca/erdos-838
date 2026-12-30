"""Evaluate the margins in the published thirds table, using exact fractions."""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


def load_evaluator(folder):
    script = folder / "verify.py"
    assert sha256(script.read_bytes()).hexdigest() == (
        "3ee87632d91edd25a15eb18baecfdee5136c1d9af8836871e565771d6eacb8c5")
    spec = spec_from_file_location("thirds_evaluator", script)
    calc = module_from_spec(spec)
    spec.loader.exec_module(calc)
    return calc


def check(folder):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    calc = load_evaluator(folder)
    marks = calc.previous("quadrature",
        "ef3cce515bc76ed59660d829426ac9c8af61842c856eafb888e6df8f34d6d0c6")
    assert len(marks.EXPECTED) == len(marks.rows()) == 22
    assert len(calc.KNOTS) == 50
    rows = []
    simple = []
    for row, (idx, cost, top, _, tail) in zip(marks.rows(), marks.EXPECTED):
        m0, ends, sigma14 = marks.controls(row)
        m = Q(m0, marks.R)
        beta = 1-m
        assert sigma14 == cost and beta == Q(idx, 100)
        sigma = Q(cost, 10**14)
        # Each interval contributes both endpoint traces with the same M_q.
        penalty = max(Q((marks.P-u)*y[-1][2], 2*marks.P*marks.RH*marks.RK)
                      for u, _, _, _, y in ends)
        L = beta-penalty
        pivot, bound = Q(top, 10**9), Q(tail, 10**9)
        assert 0 <= penalty <= min(beta, Q(1, 4))
        for dest, slope in ((rows, L), (simple, max(0, beta-Q(1, 4)))):
            assert 0 <= slope < pivot < 1 and 0 < bound < 1
            gap = 1-max(bound, pivot+(pivot-slope)/6560)
            assert 0 < gap < 2*m
            new = ((2*m-gap)/(2+gap), Q(0), 2*sigma/(2+gap))
            dest.append(new)
            if dest is rows:
                print("margin", idx, L, gap, new[0], new[2])
    for b in calc.GAP:
        calc.verify_convex(b)
    assert len(calc.TS) == len(calc.SLOPES) == 12
    assert len(calc.MS) == len(calc.XS) == 15
    rest = [calc.scale(Q(t, 100), Q(q, 10**5))
            for t, q in zip(calc.TS, calc.SLOPES)]
    rest.extend(calc.plain(Q(m, 1000), Q(x, 10**5))
                for m, x in zip(calc.MS, calc.XS))
    # The first 22 rows have a = 0 in both variants.
    knots = [Q(n, 10**6) for n in calc.KNOTS]
    endpoint = knots[22] + sum((1+a)*(right-left)
                               for (_, a, _), left, right in zip(rest, knots[22:], knots[23:]))
    assert endpoint == Q(720507482334986011, 729092000000000000) < 1
    coarse = calc.evaluate(simple+rest)
    tight = calc.evaluate(rows+rest)
    assert coarse*10**16//1 == 4008003873218346
    assert tight*10**16//1 == 4008016101093405
    assert tight > coarse > Q(501, 1250)


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[1] / "thirds")
