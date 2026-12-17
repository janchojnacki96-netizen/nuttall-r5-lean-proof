"""CXL: profile and frequency checks in log r. No determinants."""
from math import log, atanh, acos, cosh, pi, exp, sqrt


def v(x):
    return atanh(1-(1-x)**4)


def R(x):
    return cosh(v(x))*(acos(1-(1-x)**4)-pi/2*(1-x)**3)/v(x)


c1, c2 = R(1/3), R(1/6)
critical = 1/(8*v(1/3)*(c1-c2))
assert abs(critical-4.70889457728) < 1e-10


def candidate(T, L):
    if L >= 3*T or L-T > 15:
        # L-T>15 makes b>pi/2 in all tests.
        return 0.
    x = L/(3*T)
    return R(x)-exp(L-T)*T/(8*v(x))


def profile(T, L):
    return max(c2, candidate(T, L))


num = 0
for j in range(6, 29):
    L = 2**j*log(2)
    for k in range(121):
        T = L*(1+k/121)
        value = max([c2]+[candidate(T, 2**i*log(2)) for i in range(1, j+4)])
        assert abs(value-profile(T, L)) < 1e-13
        num += 1

# Transition scale and the long interval.
for lam in (1., .99*critical, critical, 1.01*critical, 10., 100.):
    target = max(c2, c1-1/(8*lam*v(1/3)))
    L = 2**28*log(2)
    assert abs(profile(L+log(lam*L), L)-target) < 5e-8
for a in (1.05, 1.25, 1.5, 1.8, 1.98):
    assert abs(profile(a*L, L)-R(1/(3*a))) < 1e-13

# Uniform quadrature in log log r. The predicted upper frequency is log2(a).
m = 12000
samples = [profile(L*2**((i+.5)/m), L) for i in range(m)]
for a in (1.05, 1.25, sqrt(2), 1.5, 1.9):
    cut = R(1/(3*a))
    mass = sum(y > cut for y in samples)/m
    assert abs(mass-log(a)/log(2)) < 1/m
print("PASS", num, "profile comparisons, 11 scaling checks and 5 weighted tails")
