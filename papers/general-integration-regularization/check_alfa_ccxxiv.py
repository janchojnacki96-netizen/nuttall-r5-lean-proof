"""Numerical checks of (224.1) using the finite profile (207.4)."""
from math import asin, cosh, exp, log, pi, sqrt


def coordinate(k, x):
    z = (1-x)**(1/k)
    return .5*log((2-z)/z)


def profile(k, x):
    v = coordinate(k, x)
    return cosh(v)/v*(2*asin(sqrt((1-x)**(1/k)/2))-pi/2*(1-x)**((1-k)/k))


def peak(k):
    lo, hi = 1e-6, .999
    for _ in range(70):
        a, b = (2*lo+hi)/3, (lo+2*hi)/3
        if profile(k, a) < profile(k, b):
            lo = a
        else:
            hi = b
    return (lo+hi)/2


def left(k, y, sigma):
    lo, hi = 1e-7, sigma
    for _ in range(64):
        mid = (lo+hi)/2
        if profile(k, mid) < y:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def finite(k, T, points, gamma):
    val = max(0, pi*(1-k)/2-1)
    for u in points:
        if u >= T:
            continue
        x = u/T
        cost = gamma*u-T+log(k*T/(2*coordinate(k, x)))
        if cost < 2:
            val = max(val, profile(k, x)-exp(cost))
    return val


def example(k, a, b):
    sigma = peak(k)
    base = max(0, pi*(1-k)/2-1)
    full = profile(k, sigma)
    L, H = base+a*(full-base), base+b*(full-base)
    l, h = left(k, L, sigma), left(k, H, sigma)
    rho, gamma = h/l, 1/h
    first = 1.e7
    pts = [first*rho**j for j in range(-2, 4)]
    times = [first*gamma*rho**(j/3000) for j in range(3001)]
    values = [finite(k, t, pts, gamma) for t in times]
    assert abs(min(values)-L) < .0005
    assert abs(max(values)-H) < .0005
    print("k, target and sampled endpoints", k, (L, H), (min(values), max(values)))


if __name__ == "__main__":
    for k in (.25, 1-2/pi, .4):
        for fractions in ((.25, .75), (.4, .55), (.6, .95)):
            example(k, *fractions)
    print("PASS 9 pairs of endpoints and 27009 profile evaluations")
