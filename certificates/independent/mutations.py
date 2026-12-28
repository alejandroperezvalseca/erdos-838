"""Alter the data in eleven ways. The third checkers must reject every altered file.

Run from this directory, with check_windows compiled:
    python3 mutations.py ../upper_bound.json ../lower_bound.json TEMPORARY_DIRECTORY
"""
import json, sys, subprocess, copy, os
from concurrent.futures import ThreadPoolExecutor
fb, fe, tmp = sys.argv[1:4]
b = json.load(open(fb)); e = json.load(open(fe)); jobs = []
def add(name, base, f, cmd):
    x = copy.deepcopy(base); f(x); p = os.path.join(tmp, name + ".json"); json.dump(x, open(p, "w")); jobs.append((name, cmd(p)))
B = lambda p: [sys.executable, "check_upper.py", p]
E = lambda p: [sys.executable, "check_lower.py", p, "./check_windows"]
def few(x, i):  # moves entry i to the front so that the failure comes early
    x[1].insert(0, x[1].pop(i))
def m1(x): few(x, 100); x[1][0][0][5][0] += 3000                      # symbol rate +3e-6
def m2(x): few(x, 200); r = x[1][0][0][4][0]; r[4][1] = 10**9 - r[4][1]  # probability on the wrong branch
def m3(x): few(x, 300); q = x[1][0][0][3][3][0]; i = next(i for i, v in enumerate(q) if v); q[i] += 1  # row does not add up to 1
def m4(x): x[1][7][2] = x[1][7][2] * 1001 // 1000                     # density +0.1 %
def m5(x): few(x, 50); x[1][0][0][4].pop(0)                           # missing rule
def m6(x): few(x, 250); r = x[1][0][0][4][0]; r[4][0] += 1            # margin larger than the separation
def n1(x): x["windows"][0][1][3][2] -= 1                              # q of row 3, -1e-9
def n2(x): x["windows"][0][1][0][6][1000] += 100                      # one value of f0, +1e-7
def n3(x): x["windows"][0][1][6][1] += 10                             # beta of row 6, +1e-8, see (16)
def n4(x): x["windows"][0][1][9][0] += 10                             # tau +1e-8
def n5(x): x["windows"][0][1][5][5][17] += 1000                       # one probability, +1e-6
for i, f in enumerate((m1, m2, m3, m4, m5, m6), 1): add(f"upper{i}", b, f, B)
for i, f in enumerate((n1, n2, n3, n4, n5), 1): add(f"lower{i}", e, f, E)
def run(j):
    r = subprocess.run(["nice"] + j[1], capture_output=True, text=True); return j[0], r.returncode, (r.stderr.strip().splitlines() or r.stdout.strip().splitlines())[-1]
accepted = 0
with ThreadPoolExecutor(2) as ex:
    for n, c, t in ex.map(run, jobs):
        print(n, "rejected" if c else "ACCEPTED", "|", t[:150])
        accepted += c == 0
if accepted: sys.exit(f"{accepted} altered files accepted")
