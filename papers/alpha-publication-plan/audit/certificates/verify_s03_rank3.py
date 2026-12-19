#!/usr/bin/env python3
"""Rational arithmetic checks accompanying S03 rank-three analytic audit."""
from fractions import Fraction as F
from math import factorial

def exp_bounds(y, n=120):
    assert 0 <= y < n+2
    term = s = F(1)
    for k in range(1, n+1):
        term *= y/k
        s += term
    q = term*y/(n+1)
    return s, s+q/(1-y/(n+2))

def atan_bounds(z):
    s = sum(((-1)**k*z**(2*k+1)/(2*k+1) for k in range(14)), F(0))
    return s, s+z**29/29

p0,p1=atan_bounds(F(1,5))
q0,q1=atan_bounds(F(1,239))
pi_lo,pi_hi=16*p0-4*q1,16*p1-4*q0 # Machin
assert F("3.14159") < pi_lo < pi_hi < F("3.14160")
assert F("1.41421")**2<2
assert F("1.63936")**2>F(43,16)
assert pi_lo*exp_bounds(8*F("1.41421"))[0]>250000
assert pi_hi*exp_bounds(F(43,4)*F("1.63936"))[1]<150000000

d=F(1,250000)
assert 1+F(260,2000000)/2 < F("1.00004")**2
assert exp_bounds(F(260,250000)*F("1.00004"))[1]<F("1.0011")
assert F("1.0011")*F("1.00004")**2*F("1.03")<F("1.032")
assert F("1.0011")*F("1.00004")**3*(1+3*F(".030"))<F("1.10")
assert F("1.0011")*F("1.00004")**4*(1+6*F(".030")+3*F(".030")**3)<F("1.19")
assert exp_bounds(F(".26"))[1] < F("1.3")
assert 9*F(3,4)/(36*F("1.41421")**3) < F(".068")
# Local correction (use deliberately loose bounds on the explicit ninth-power term).
for j,base,target in [(2,F(1032,1000),F("1.04")),
                      (3,F("1.10"),F("1.12")),
                      (4,F("1.19"),F("1.25"))]:
    assert base+F(".1")*d+2*factorial(j)*4**j*d*d < target
assert F("1.018")-F(".1")*d-2*factorial(2)*4**2*d*d>F("1.01")
M=F("272.66")
assert F("1.01")-d*M*M>F(".70")
assert 3*F("1.01")**2-d*(6*F("1.04")*M*M+4*F("1.12")*M+F("1.25"))>F("1.19")
assert 1-F("1.04")*d*260**2/2 > F(".85") # sufficient for local expectation
assert exp_bounds(F(".141"))[1]*F(".86")<1
assert F("1.001")>exp_bounds(F(81,32)*d+F(3,2*250000-3))[1]

# e > 2.718 from its positive power series; Chernoff rate at 260.
assert sum((F(1,factorial(k)) for k in range(8)), F(0))>F("2.718")
prob=F(13,6)**120/F("2.718")**140
assert prob < F("4e-21")
for j,tol in [(2,F("3.3e-20")),(4,F("1.3e-19"))]:
    assert (2**j-1+F("1.001")*2**j)*prob+F("1e-100") < tol
assert 20*16 < 2**9 and F("2.718")**250 > 2**9 * 10**100

a=F("3.3e-20"); c=F("1.3e-19"); Q=F(".85"); d_min=F(1,150000000)
assert F(".70")*d_min*Q-a>F("3.9e-9")
assert (F("1.19")-F("1.04")**2)*d_min**2*Q-c-2*F("1.04")*d*a-a*a/Q>F("3.9e-18")
print("S03_J3_RATIONAL_PASS")
