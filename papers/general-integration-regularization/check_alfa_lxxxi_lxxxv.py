"""Alfa LXXXI--LXXXV, diagnostics for profiles, ties and changes of scale.
Uses the scalar functions of check_alfa_lxxvii_lxxx.py. Synthetic data only.
"""
from math import atan, cosh, exp, log, log1p, pi, tanh

from mpmath import mp
from check_alfa_lxxvii_lxxx import G, B, data

if not __debug__:
    raise RuntimeError("Run without -O")


def R(k, sigma):
    if sigma >= 1:
        return 0.
    if sigma <= 0:
        return pi*(1-k)/2-1
    x = log1p(-sigma)/k
    v = (log(2-exp(x))-x)/2
    return cosh(v)*(2*atan(exp(-v))-pi/2*exp((1-k)*x))/v


def peak(k):
    lo, hi = 0., 1.
    for _ in range(72):
        a, b = (2*lo+hi)/3, (lo+2*hi)/3
        if R(k, a) < R(k, b):
            lo = a
        else:
            hi = b
    return (lo+hi)/2


def gaps():
    count = 0
    for k in (.25, .375, .4, .45):
        s = peak(k)
        for j in range(1, 150):
            x = s*(.5+.5*j/150)
            pair = max(0, R(k, 0), R(k, x), R(k, 2*x))
            all_terms = max([0, R(k, 0)]+[R(k, x*2**i) for i in range(-18, 5)])
            assert abs(all_terms-pair) < 1e-11
            count += 1
    print("PASS", count, "geometric gaps, direct versus adjacent maxima")


def cap():
    # r=exp(L) need not be representable. Work with logarithms of costs.
    for k in (.25, .4):
        for gamma in (.9, 2., 3., 5., 7.):
            s = min(peak(k), 1/gamma)
            expected = max(0, R(k, s))
            for L in (1200, 12000, 120000):
                score = max(0, R(k, 0))
                for n in range(1, min(int((L+40)/gamma)+1, L)):
                    x = n/L
                    logz = log1p(-x)/k
                    v = (log(2-exp(logz))-logz)/2
                    cost = k*L/2*exp(gamma*n-L)/v
                    score = max(score, R(k, x)-cost)
                assert score <= expected+1e-10
                if L == 120000:
                    assert abs(score-expected) < .0003
    print("PASS 30 profile calculations with exponential costs")


def slopes():
    # Evaluate H_x at fixed C, independent of the total derivative of B.
    for k0, x0 in ((".25", ".25"), (".4", ".5"), (".45", ".75")):
        k, x, t = mp.mpf(k0), mp.mpf(x0), mp.mpf(".0001")
        C = B(k, x, 0, t)
        def H(z):
            v = data(k, z, t)[3]
            return mp.diff(lambda theta: G(k, z, C, theta), t)/v
        slope = mp.diff(H, x)
        assert abs(slope) > mp.mpf("1e-6")
        for j in (5, 10, 15):
            h = mp.mpf(10)**(-j)
            charge = G(k, x+h, C, t)
            derivative = mp.diff(lambda theta: B(k, x+h, charge, theta)-B(k, x, 0, theta), t)
            assert abs(derivative/h-slope) < 100*h*(1+abs(slope))
    print("PASS 9 secant comparisons at tied thresholds")


def competition():
    # Check the limiting two-window determinant and the endpoint loss.
    for i in range(1, 101):
        beta2 = tanh(i/20)**2
        assert (1+1)**2-beta2 > 0 and (1-1)**2-beta2 < 0
    for m in (3, 10, 20, 100):
        exact = sum(1/(j-i) for i in range(m) for j in range(i+1, m))
        assert exact <= m*(1+log(m))
    print("PASS 100 sign contrasts and 4 ordered gap sums")


if __name__ == "__main__":
    gaps()
    cap()
    slopes()
    competition()
