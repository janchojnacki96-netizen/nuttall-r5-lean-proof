"""Finite checks for B3-B5. Python 3, standard library only.

This is an exactly stratified toy model, not data for m(r).
Each index has a parity bit, a fast fractional part u and a slower phase
theta=2*pi*t. They are all generated from the same integer. The two
thresholds in the toy exception count are chosen at grid boundaries.
"""
from math import fsum, pi, sqrt
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run without -O")

y0 = pi / sqrt(8)
chi = pi**2 * y0 / (16 * (y0 - 1))


def ramp(s):
    if s <= 0:
        return 0.0
    if s < chi:
        return 2 * s**1.5 / (3 * sqrt(chi))
    return s - chi / 3


def cdf(z):
    return fsum(ramp(z-1-2*j) - ramp(z-2-2*j) for j in (0, 1)) / 2


def direct(z):
    """Integrate the clipped affine-in-v^2 CDF directly, interval by interval."""
    total = 0.0
    for j in (0, 1):
        a = z - 1 - 2*j
        left = sqrt(max(0, min(1, (a-1)/chi)))
        right = sqrt(max(0, min(1, a/chi)))
        total += left + a * (right-left) - chi * (right**3-left**3) / 3
    return total / 2


def check_formula():
    knots = [a + b for a in range(1, 5) for b in (0, chi)]
    for z in knots + [i/100 for i in range(-100, 1301)]:
        assert abs(cdf(z) - direct(z)) < 1e-13
    assert cdf(1) == 0 and abs(cdf(4 + chi) - 1) < 1e-13
    print("CDF agrees with clipped integral at all 8 knots and 1401 grid points")
    print("chi=%.10f  mean=%.10f" % (chi, 2.5 + chi/3))


def sample(m):
    assert m % 8 == 0
    n = 2*m*m
    values = []
    bins = [[[0, 0] for _ in range(m)] for _ in range(m)]
    excluded = 0
    for r in range(n):
        a, rem = divmod(r, 2*m)
        b, parity = divmod(rem, 2)
        # t=(r+1/2)/n and u=(rem+1/2)/(2*m), midpoint grid.
        # The integer k represents 2*n*dist(t,1/4+Z/2).
        k = abs((2*r+1) % n - n//2)
        v = abs(4*k - n) / n
        u = (2*rem+1) / (4*m)
        negative = n//2 < 2*r+1 < 3*n//2
        j0 = int(negative == bool(parity))
        bins[a][b][j0] += 1
        # dist(t,1/4+Z/2)<=1/m or dist(u,Z)<1/8.
        if k*m <= 2*n or min(2*rem+1, 4*m-2*rem-1)*8 < 4*m:
            excluded += 1
        values.append(2 + 2*j0 - u + chi*v*v)
    assert all(bits == [1, 1] for row in bins for bits in row)
    assert Q(excluded, n) == 1 - (1-Q(4,m))*(1-Q(2,8))
    # In a cell, t and u each vary by <=1/m. The sign of cos(2*pi*t)
    # is constant inside it and v changes by <=8/m. Couple to uniform
    # t,u in the cell with the same parity. The CDF is 1/2-Lipschitz.
    values.sort()
    err = 0.0
    for i, z in enumerate(values):
        f = cdf(z)
        err = max(err, (i+1)/n - f, f - i/n)
    assert err <= (16*chi + 1)/(2*m) + 1e-13
    assert abs(fsum(values)/n - 2.5 - chi/3) <= (16*chi + 1)/m
    print("m=%d  n=%d  excluded=%d  exact cell counts OK  KS=%.8f" %
          (m, n, excluded, err))


if __name__ == "__main__":
    check_formula()
    for m in (64, 128, 256, 512):
        sample(m)
