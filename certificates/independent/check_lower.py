#!/usr/bin/env python3
"""Third checker for Section 8 of the article (Theorem 3).

Written by another AI agent from the text of the article and the data file,
without reading the two original checkers. Inequality (16) is verified by
check_windows.cpp. This program does the rational comparison of Section 8.6 in
its two forms.
Usage:  python3 check_lower.py ../lower_bound.json ./check_windows
"""
import sys, json, subprocess
from fractions import Fraction as Fr

data = json.load(open(sys.argv[1]))
assert set(data) == {"windows", "tests"} and len(data["windows"]) == 1 and len(data["tests"]) == 1
h, rows = data["windows"][0]
assert h == 11 and len(rows) == 10
out = [f"{h} {len(rows)}"]
for r in rows:
    tau, beta, q, rho, b, p, f = r
    assert len(b) == h - 1 and len(p) == 2 ** (h - 2)
    out.append(" ".join(map(str, [tau, beta, q, rho, *b, *p, len(f), *f])))
res = subprocess.run([sys.argv[2]], input="\n".join(out), text=True)
ok = res.returncode == 0

c0, d, seq = data["tests"][0]
C0 = Fr(c0, 10**15)
assert C0 == Fr(25, 64) and d == 614
assert [4 * rows[i][3] for _, i in seq] == [k * 10**9 for k in (3, 2, 2, 2, 1, 1, 0, 0, 0, 0)]
assert [e for e, _ in seq] == [630, 672, 694, 706, 730, 746, 792, 824, 864, 946]


def run(step, unit, quadratic):
    u = x = Fr(d, 1000)
    z = u - 2 * u * u / 3
    n = 0
    for end, i in seq:
        tau, beta, q, rho = (Fr(v, 10**9) for v in rows[i][:4])
        a = tau - beta
        while u < Fr(end, 1000):
            H = step
            x1 = x + rho * H
            q0 = (a * z - q * C0 + beta * (1 - u) * x) / x
            if quadratic:
                k = q0
                F = (a - rho) * k + beta * ((1 - u) * rho - x)
                den = 2 * x - (a - 2 * rho) * H
                assert den > 0
                l = min(F / (2 * x), (F - beta * rho * H) / den)
                dz = k * H + l * H * H
                # direct check of the residual at three points (cubic in t with a root at 0)
                for t in (H / 3, H / 2, H):
                    y = z + k * t + l * t * t
                    assert (x + rho * t) * (k + 2 * l * t) <= a * y - q * C0 + beta * (1 - u - t) * (x + rho * t)
                new = z + dz
                z = Fr((new.numerator * unit) // new.denominator, unit)
            else:
                den = x1 - a * H
                assert den > 0
                k = min(q0, (a * z - q * C0 + beta * (1 - u - H) * x1) / den)
                inc = k * H
                z += Fr((inc.numerator * unit) // inc.denominator, unit)
            u += H
            x = x1
            n += 1
        assert u == Fr(end, 1000)
    return z, n


for args, want in (((Fr(1, 10**5), 10**15, False), Fr(390705349819173, 10**15)),
                   ((Fr(1, 10**3), 10**18, True), Fr(390706843719003188, 10**18))):
    z, n = run(*args)
    unit = args[1]
    print("quadratic" if args[2] else "linear", n, "steps: P(0.946) >=", (z.numerator * unit) // z.denominator,
          "/", unit, " >= figure in the article:", z >= want, " > 25/64:", z > C0)
    ok &= z >= want and z > C0
print("PASS" if ok else "FAIL")
sys.exit(not ok)
