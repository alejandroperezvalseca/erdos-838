#!/usr/bin/env python3
"""Integer inequalities (2) and the rational upper bound in Theorem 1 of the article."""
from fractions import Fraction as F
from math import comb, prod

m = [326,284,174,99,54,28,15,7,4,2,1,1]
rows = [(2,206389,1516),(4,43673,3582),(8,9794,7987),(16,2288,17099)]
A, T, M = 2387, 2**18, sum(m)
D = F(sum((2*j+3)*v for j,v in enumerate(m)),2)
assert (M,D,A*T) == (995,F(5975,2),625737728)
assert sum(t for r,t,b in rows) == T
assert M**(2*M) >= (2**(2*A+1))*prod(v**(2*v) for v in m)
for r,t,b in rows:
    assert r*b*t >= A*T and M*t+1 <= 2**28 and t >= 24*28
    assert prod(comb(r*j+r//2,r//2)**v for j,v in enumerate(m)) >= 2**b
assert 3*D/(8*A)*F(1024,1023) == F(382400,813967) < F(2349,5000)
print('PASS  limsup <= 382400/813967 < 0.4698')
