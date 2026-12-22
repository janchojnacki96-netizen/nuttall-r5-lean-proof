#!/usr/bin/env python3
"""Rational endpoint checks for the estimates in Klin_Schura.md.

The reductions to endpoints, including the derivatives and monotonicities,
are in the text. The constants printed by this test are not samples of D.
"""
from fractions import Fraction as Q
from math import factorial
from collections import Counter

count = Counter()


def check(label, claim):
    if not claim:
        raise AssertionError(label)
    count[label] += 1


def series(x, n=20):
    """Enclose 2 atanh(x) for 0 <= x <= 1/3 by summing positive terms."""
    if not 0 <= x <= Q(1, 3):
        raise ValueError(x)
    a = 2*sum(x**(2*k+1)/(2*k+1) for k in range(n))
    return a, a+2*x**(2*n+1)/((2*n+1)*(1-x*x))


def log_bounds(q):
    """Scale to [1,2), then use the atanh series. Round out to 14 digits."""
    if q <= 0:
        raise ValueError(q)
    q, k = Q(q), 0
    while q >= 2:
        q /= 2
        k += 1
    while q < 1:
        q *= 2
        k -= 1
    a, b = series((q-1)/(q+1))
    u, v = series(Q(1, 3))
    a += min(k*u, k*v)
    b += max(k*u, k*v)
    scale = 10**14
    return Q(a*scale//1, scale), Q(-((-b*scale)//1), scale)


def lo(q):
    return log_bounds(q)[0]


def hi(q):
    return log_bounds(q)[1]


def lower_sine(x):
    # The first omitted term is positive and the tail decreases at x <= 3.
    return sum(Q((-1)**k*x**(2*k+1), factorial(2*k+1)) for k in range(10))


def lower_exp(x):
    return sum(Q(x)**k/factorial(k) for k in range(19))


def constants():
    # Classical rational enclosures for pi. Logarithms here are natural.
    pi0, pi1 = Q("3.14159"), Q("3.14160")
    T = 3*10**12
    check("sector", (9*10**12+1)*Q("1.0001") < pi0*T)
    check("angle", Q("1.0001")**2*(1-Q(1, 4*T*T)) > 1)
    g = lo(7*10**11)
    check("count", Q(".1038")+(Q(".2573")*hi(g)+Q("9.3675"))/g < Q(".481"))
    check("scale", (hi(10**12)-1-lo(2*pi0))/(2*pi0) < 4)
    check("scale", 27-1-hi(2*pi1) > 24)
    check("scale", Q("2.0001")/(2*pi0) < Q(".32"))
    check("scale", Q("2.71") < lower_exp(1))
    check("scale", 60*300**3 < Q(".001")*T and Q(60, 300**2) < Q(".001"))
    check("scale", 4*300**22 < Q(".0001")*Q("2.71")**300)
    # Eq. (12). Bound exp(0.001) by the geometric series.
    c, y, E = Q(".9999"), Q(".8"), Q(1000, 999)
    check("geometric", E/(c*c-E*y*y) < 3)
    check("geometric", (1-y*y)/(1-E*y*y/c**2) < Q("1.003"))
    check("geometric", E*(1+Q(2, 24))*Q("1.003")/c
          + Q(3*31, 1)/Q("2.71")**27 < Q("1.10"))
    check("geometric", hi((1+y)/(1-y))/(2*y) <= 1+Q(".6")*y*y)
    # Eqs. (13)-(15), with the two monotone regimes split at 30.5.
    check("means", Q(3, 300)+Q("7.5")/(2*pi0) < Q("1.3"))
    check("means", Q("3.0002")**2/(4*y*y) < Q("3.55"))
    check("means", Q("3.331")+Q(".768")**2/(4*Q("1.47")) < Q("3.55"))
    check("means", Q("3.55")/(Q(".46")*pi0) < Q("2.5"))
    check("integral", hi(8*pi1) < Q("3.23"))
    check("integral", lo(2)-Q("1.001")*hi(Q(5, 3)) > Q(".17"))
    check("integral", 2*pi1*2*Q("1.001")/(60*27**3) < Q(".17"))
    H = Q("30.5")
    L = H-1-lo(2*pi0)
    for lower_g in [lo(T), H+lo(5/L)]:
        check("integral", lower_g-Q("3.23") > Q(".91")*L)
        check("integral", lower_g-hi(60*H**3) > Q(".51")*L)
    check("integral", Q(".91")*Q(".51") > Q(".46"))
    check("integral", Q(".09") > Q(1, 24) and Q(".49") > Q(1, 24)+3/H)
    # (16)-(17) and the phase bound.
    H = 27
    check("union", Q(".49")*60-3*Q(1, H**2) >= 28)
    check("variance", Q(4, 3)+Q(4, 9*H) < Q("1.36") and 2+Q(2, H) < Q("2.2"))
    check("variance", 24*Q("2.1")*(Q("1.36")*Q(".32")**2
          + Q("2.2")*Q(".32")/H) < 9)
    check("variance", 24*Q("2.1")*(5/(2*pi0)**2
          + Q("1.5")/(2*pi0*H)+Q(1, H**2)) < 8)
    check("variance", Q("1.10")*Q("1.001")**2*(1+Q(".6")*Q(".501")**2) < Q("1.5"))
    check("variance", Q(".501")**2/c**2 < Q(".26"))
    check("variance", lo(Q("1.65")) > Q(".5"))
    check("variance", -lo(1-Q(".65")*Q(26, 74)) < Q(26, 74))
    check("phase", (Q("2.99")+Q(1, T))*Q("1.0001") < 3)
    for x, bound in [(3, Q(".35")), (1, Q(".18"))]:
        check("phase", -lo(lower_sine(x)/x) < bound*x*x)
    check("phase", max(Q(".35")*Q(16, 15), Q(".18")*Q(4, 3))
          * Q("1.0001")**2 < Q(".4"))
    # H >= 300. The exponent in (23) is decreasing after this endpoint.
    H = 300
    check("low", 4*H < Q("2.71")**18/2)
    check("low", 500*H**11 < Q("2.71")**75)
    check("low", 5*hi(H**5)/H**5 < Q(".5"))
    check("Pieri", 2*10**4*3*4 < H**4)
    check("Pieri", 44*hi(H) < Q(".85")*H)
    check("Pieri", Q(20, H**2)+2*hi(2)/H < Q(".01"))
    check("Pieri", Q(8, H**2-8) < Q(".1"))
    check("Pieri", Q("0.07")*H > 20 and Q(2, 2**20-2) < Q(".1"))


if __name__ == "__main__":
    constants()
    print(dict(count))
    print("PASS", sum(count.values()))
