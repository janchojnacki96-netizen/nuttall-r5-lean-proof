"""Finite checks for stage 98 B2-B4. Python 3, standard library only.
Integer differences verify Fejer coefficients exactly. The other checks
sample finite grids or selected progressions using double precision.
No values of m(r) or asymptotic estimates are certified by this test.
"""
from collections import Counter
from math import cos, fsum, pi, sin, sqrt
from cmath import exp

if not __debug__:
    raise SystemExit("Run without -O")

TOL = 1e-9


def norm(t):
    return abs(t - round(t))


def geom(t, n):
    return sum(exp(2j*pi*l*t) for l in range(n))


def fejer(t, q):
    return 1 + 2*fsum((1-k/q)*cos(2*pi*k*t) for k in range(1, q))


def kernel_integral(t, a, b, q):
    # Integral of F_q(t-s) over [a,b], computed by the finite expansion.
    return b-a + fsum((1-k/q)*(sin(2*pi*k*(t-a))-sin(2*pi*k*(t-b))) /
                       (pi*k) for k in range(1, q))


def kernel_check(q, rho):
    counts = Counter(i-j for i in range(q) for j in range(q))
    assert counts == {k: q-abs(k) for k in range(1-q, q)}
    grid = [i/256 for i in range(256)]
    for t in grid:
        f = fejer(t, q)
        assert f >= -TOL and abs(f - abs(geom(t, q))**2/q) < TOL
        if norm(t):
            assert f <= 1/(4*q*norm(t)**2) + TOL
    assert abs(fsum(fejer(t, q) for t in grid)/len(grid)-1) < TOL
    tail = kernel_integral(0, rho, 1-rho, q)
    assert 0 <= tail <= 1/(2*q*rho)
    print("q=%d coefficients exact, kernel grid OK, tail=%.9f" % (q, tail))


def arcs(centers, radius):
    # Cut at 0, intersect with [0,1], then merge overlaps.
    pieces = sorted((max(0, c+i-radius), min(1, c+i+radius))
                    for c in centers for i in (-1, 0, 1))
    out = []
    for a, b in pieces:
        if b <= a:
            continue
        if out and a <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], b))
        else:
            out.append((a, b))
    return out


def length(pieces):
    return sum(b-a for a, b in pieces)


def arc_check(q, rho):
    cases = 0
    for radius in (1/32, 1/8):
        for j in range(33):
            centers = (1/64, (1/64+j/32) % 1)
            parts = arcs(centers, radius)
            expected = 2*radius + min(2*radius, norm(centers[0]-centers[1]))
            assert length(parts) == expected
            enlarged = arcs(centers, radius + rho)
            assert length(enlarged) <= expected + 4*rho
            for i in range(128):
                t = i/128
                indicator = int(min(norm(t-c) for c in centers) <= radius)
                smooth = fsum(kernel_integral(t, a, b, q) for a,b in enlarged)
                assert indicator <= smooth + 1/(2*q*rho) + TOL
                cases += 1
    print("q=%d arc lengths and convolution majorant OK (%d samples)" % (q, cases))


def progressions(q, rho):
    slopes = (0, 1/4, 5/17, 1/4 + 2**-20, sqrt(2)-1, pi/17)
    n = 127
    S = [0.0]*q
    total = predicted = 0
    for j, slope in enumerate(slopes):
        start = (j+1)/13
        centers = (j/16, (j+1)/8)
        radius = 1/8
        predicted += n * length(arcs(centers, radius))
        total += sum(min(norm(start+l*slope-c) for c in centers) <= radius
                     for l in range(n))
        for k in range(1, q):
            size = abs(geom(k*slope, n))
            d = norm(k*slope)
            bound = min(n, 1/(2*d)) if d else n
            assert size <= bound + TOL
            S[k] += size
    error_bound = ((4*rho+1/(2*q*rho))*n*len(slopes) +
                   4/pi*fsum(S[k]/k for k in range(1, q)))
    assert abs(total - predicted) <= error_bound + TOL
    print("q=%d geometric sums and shifted-arc count OK (%d progressions)" %
          (q, len(slopes)))


if __name__ == "__main__":
    for q in (32, 64):
        rho = 1/16
        kernel_check(q, rho)
        arc_check(q, rho)
        progressions(q, rho)
