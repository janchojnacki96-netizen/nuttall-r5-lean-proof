"""Alfa LXX--LXXIV. Exact small determinants, limiting shapes and phase models.
The torus tests check the pushforward of uniform measure, not equidistribution
of the true saddle points. No effective first order or theta result follows.
"""
from collections import Counter
from fractions import Fraction as Q
from math import ceil, cos, exp, factorial, log, pi, sin, sqrt

import sympy as sp
from mpmath import mp

if not __debug__:
    raise RuntimeError("Run without -O")


def moments():
    for q in range(2, 6):
        def det(p, z):
            def entry(i, j):
                n = int(2*q-1-i-j)
                return sp.S.Zero if n < 0 else sp.Rational(z**n, factorial(n))
            return sp.Matrix(p, p, entry).det()

        for p in range(1, 2*q):
            base = det(p, q)
            v = sp.Rational(1, 3)
            assert base != 0
            assert det(p, q-v)/base == (1-v/q)**(p*(2*q-p))
            lam = sp.Rational(p, q)
            assert sp.Rational(p*(2*q-p), 2*q*q) == 4*lam*(2-lam)/8

    for p in range(1, 7):
        def mu(k):
            return sum((n+1)*n**k for n in range(-2, 6))

        M = sp.Matrix(p, p, lambda a, b: mu(a+b))
        c = M.LUsolve(sp.Matrix([-mu(p+j) for j in range(p)]))
        dM = sp.Matrix(p, p, lambda a, b: -mu(a+b+1))
        assert (M.inv()*dM).trace() == c[-1]
    print("PASS 24 exact circle determinants and 6 monic coefficients")


def violates(F, t):
    return F(t) < 0 or F(t)**2 < F(t-1)*F(t+1)


def profiles():
    assert violates(lambda z: 1+2*exp(-z), 0)
    for c in range(-8, 9):
        assert violates(lambda u: 1+2*exp(-u)*(c-u), c+1)
        assert 1+2*exp(abs(c)+1)*(c-abs(c)-1) < 0
    count = 0
    for B in (12, 24, 48):
        eps = exp(-B)
        a = pi*eps/2
        h = 8*log(2)*eps/B
        b2 = 8*h
        delta = b2*pi*pi*eps*eps/64
        assert sqrt(delta) > a*a
        for R in (0.12, 1, 1/a, B/eps):
            for j in range(-24, 25):
                y = j*pi/24
                J = 2*a*R*sin(y)
                if J <= 0.5:
                    assert 1-J-delta*R*R > 0
                for s in (0, 1, B, 20*B, 80*B):
                    d2 = mp.exp(s)/R+delta*R*mp.exp(-s)-2*a*a*cos(y+a*s)
                    assert d2 >= (2*sqrt(delta)-2*a*a)*(1-1e-12) > 0
                    count += 1
    # Finite positive D in the last case of (74.3).
    for D in (0.25, 0.5, 1, 4):
        for x in (-2, -1, 0, 1, 2):
            assert violates(lambda s: 1+2*exp(-s)*(x+D*s), max(1, -x/D)+4)
    print("PASS limiting profiles, 20 lower-order obstructions and", count, "curvatures")


def torus():
    def indicator(y, parity):
        return int(((y+Q(1, 4)) % 1 < Q(1, 2)) != bool(parity))

    grid = [Q(2*j+1, 64) for j in range(32)]
    for parity in (0, 1):
        for delta in map(Q, ("-1.5", "-1", "-0.25", "0", "0.25", "0.5", "1", "1.5", "2")):
            n = delta//1
            g = delta-n
            d = min(delta % 2, (-delta) % 2)
            hist = Counter()
            for u in grid:
                for y in grid:
                    X = ceil(u+delta)-ceil(u)-n
                    Y = indicator(y, parity)-indicator(y+delta/2, parity)
                    hist[X, Y] += 1
                    if delta == 1:
                        assert n+X+Y == 1+indicator(y, parity)-indicator(y, 1-parity)
            for x, px in ((0, 1-g), (1, g)):
                for z, pz in ((-1, d/2), (0, 1-d), (1, d/2)):
                    assert Q(hist[x, z], len(grid)**2) == px*pz
    print("PASS 18 exact torus histograms, 18432 samples")


def increments():
    # Synthetic slopes from (72.3) with the resonant h/2 term retained.
    eps, h = Q(1, 1000), Q(1, 4000)
    assert (1-eps+h/2)-1-2*(-eps/2) == h/2
    increments_by_kind = [Counter(), Counter()]
    old = None
    retained = 0
    for r in range(8001):
        m0 = Q(1, 16000)+r*(1-eps+h/2)
        tau = Q(1, 16000)-r*eps/2  # in turns
        signed = int(((tau+Q(1, 4)) % 1 < Q(1, 2)) != bool(r % 2))
        new = [ceil(m0), ceil(m0)-signed]
        if old is not None:
            for j in (0, 1):
                increments_by_kind[j][new[j]-old[j]] += 1
            # The rounding rule is not for exceptional strips. In particular
            # raw model values there need not even be monotone.
            if (eps < m0 % 1 < 1-eps and
                    eps < (tau+Q(1, 4)) % Q(1, 2) < Q(1, 2)-eps):
                assert new[0]-old[0] == 1
                assert new[1]-old[1] in (0, 2)
                retained += 1
        old = new
    odd, even = increments_by_kind
    assert odd[1] == 7993 and abs(even[0]-4000) <= 16 and abs(even[2]-4000) <= 16
    assert retained > 7900
    print("PASS synthetic increments away from exceptional strips", retained)


if __name__ == "__main__":
    moments()
    profiles()
    torus()
    increments()
