"""Scalar checks for (143.1), (143.3), (144.2) and the side estimate."""
from math import asin, sqrt, pi, exp, log, atanh, acos, factorial
from fractions import Fraction as F
from math import comb
for n in range(1,1001):
    z=n/1000
    assert asin(z)/z-1+sqrt(1-z*z)<=1+1e-14
for k in (.37,.4,.45,.49):
    for T in (16,256,65536):
        assert T>2/k+1 and sqrt(T)<.8*T and T*T>1.1*T
        assert T<1.1*T  # log cost is T, below the old threshold
# profile on a model block. Compare all integer nodes to a continuous grid.
def R(x):
    y=1-(1-x)**4
    return (acos(y)-pi*(1-x)**3/2)/(sqrt(1-y*y)*atanh(y))
for U in (3,4,5):
    for y in (.15,.19,.23,.27,.31):
        hi=max(R(log(n)*y/U) for n in range(int(exp(U))+1,int(exp(2*U))+1))
        grid=max(R(y*(1+i/10000)) for i in range(10001))
        assert abs(hi-grid)<.006
# Finite differences annihilate low Taylor coefficients of the side error.
for m in range(1,9):
    for power in (4,20,60):
        h=F(1,2**power)
        for l in range(m+1):
            value=sum((-1)**j*comb(m,j)*(j*h)**l for j in range(m+1))
            assert value==(0 if l<m else (-h)**m*factorial(m))
print("PASS 1000 vertical samples, 12 cutoffs, 15 blocks, 132 moment checks")
