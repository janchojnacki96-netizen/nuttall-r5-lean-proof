"""Finite diagnostics for XXX–XXXII. Python 3 and mpmath.
The contour, asymptotic errors and invertibility for growing q require proof.
"""
from cmath import acosh, cosh, exp, log, phase, sinh, sqrt
from math import acos, log as ln, pi, tan
import mpmath as mp

if not __debug__:
    raise RuntimeError("Run without -O")


def U(s, d, tau):
    c = ((1-d)/2)**.5
    H = acosh(cosh(log(s)/2)/c)
    return 2*c*sqrt(s)*sinh(H)+2*tau*s*H


def scalar():
    mp.mp.dps = 40
    cnt = 0
    for d, tau in [(0, .8), (.2, .5), (.7, .15), (.95, .02), (.999, .00049)]:
        alpha = acos(-d)
        assert 1 < (1+d)*(1+tau) < 2
        for radius, frac in [(.21, .5), (.96, .99), (1.1, .997), (4, .82)]:
            s = radius*exp(1j*frac*alpha)
            # Direct quadrature in (30.2), independent of acosh.
            f = lambda t: s/(s+t)/mp.sqrt((t-d)**2+(1-d*d))
            J = mp.quad(f, [0, .5, d if d > .5 else .6, 1, 2, mp.inf])
            P = sqrt(1+2*d*s+s*s)
            if radius > 1 and P.imag < 0:
                P = -P
            assert abs(P*(1+tau*complex(J))-U(s, d, tau)) < 1.e-10
        for t in (tau, 0.) if d else (tau,):
            for i in range(1, 101):
                angle = alpha*i/101
                assert U(exp(1j*angle), d, t).imag > 0
                assert U((1+i/100)*exp(1j*alpha), d, t).real < 0
                for r in (.001, .2, .75, .93, .99, .99999):
                    assert U(r*exp(1j*angle), d, t).real > 0
                    cnt += 1
            beta = pi/4+alpha/2+phase(1+t*(1+1j*tan(alpha/2)))
            assert pi/2 < beta < 3*pi/4
            if t == 0:
                # Check the derivative of (30.8) along the exit.
                for radius in (1.001, 1.05, 2, 10, 100):
                    s = radius*exp(1j*alpha)
                    assert U(s, d, 0).real-s.real-d < 0
    print("XXX: 20 Stieltjes integrals,", cnt, "radial tests, exit and Airy angles: PASS")


def levels():
    # Integrate the phase along a circle then a radius. Locate the level
    # by bisection. The substitution t=t0+u^2 removes the endpoint root.
    mp.mp.dps = 35
    nodes, weights = mp.gauss_quadrature(96, "legendre")
    quad = [(float((x+1)/2), float(w/2)) for x, w in zip(nodes, weights)]
    for d in (.1, .5, .9, .99):
        alpha = acos(-d)
        vals = []
        for j in range(16):
            angle = alpha*j/16
            b = alpha-angle
            base = sum(w*4*b*u*U(exp(1j*(alpha-b*u*u)), d, 0).imag for u, w in quad)
            def value(t):
                return base-2*t*sum(w*U(exp(-t*u+1j*angle), d, 0).real for u,w in quad)
            low, high = 0., 4.
            assert value(low) > 0 > value(high)
            for _ in range(43):
                m = (low+high)*.5
                if value(m) > 0:
                    low = m
                else:
                    high = m
            z = 2*exp(-m+1j*angle)
            vals.append(-z.real+2*d*(ln(2*d/abs(z))-1))
        assert all(x < y for x,y in zip(vals, vals[1:]))
        assert max(vals) < 2*d*ln(d)
        print("XXX: d =", d, "last sampled value, endpoint of (30.8):",
              round(vals[-1], 7), round(2*d*ln(d), 7))


def saddle():
    for psi in (0., .1, 1.5, 2.8, 3.1, 3.141, pi-1.e-6):
        l = tan(psi/2)
        assert abs(exp(1j*psi)*(1-1j*l)**2/(1+l*l)-1) < 1e-12
        for j in range(1, 501):
            for t in (-j/20, j/100, -1.e-3*j/(1+l), 1.e-3*j/(1+l)):
                s = t-1j*min(l*t, psi)
                assert (exp(1j*psi)*(1+s-exp(s))).real < 0
    print("XXXI: 14000 nonstationary points on (31.4), including psi=pi-1e-6: PASS")


def continuations():
    mp.mp.dps = 75
    # Taylor integral (31.8) with h=exp(x) for complex w on the left.
    W = 15*mp.exp(2.4j)
    angle = mp.arg(W)
    ray = -mp.exp(-1j*angle)
    B = lambda x: sum(x**j/mp.factorial(j) for j in range(12))
    left = mp.quad(lambda u: -ray*mp.exp(W*ray*u)*B(ray*u), [0, 1, mp.inf])
    jets = sum((-1)**j/W**(j+1) for j in range(12))
    assert abs(left-jets) < mp.mpf("1e-48")
    # Rational extension for a literal single term. Test at a point in
    # the right half-plane and continue the rotated integral to the left.
    f = lambda x: mp.exp(-mp.exp(x*x))
    coeff = mp.taylor(lambda z: f(z/(z-1)), 0, 12)
    B = lambda x: mp.polyval(coeff[::-1], x/(x-1))
    assert max(map(abs, mp.taylor(lambda x: f(x)-B(x), 0, 12))) < mp.mpf("1e-48")
    for psi in (1., 2.55):
        W = 8*mp.exp(1j*psi)
        def rotate(angle):
            ray = -mp.exp(-1j*angle)
            assert ray.real < 0 and (W*ray).real < 0
            return mp.quad(lambda u: -ray*mp.exp(W*ray*u)*B(ray*u), [0, 1, 4, 12, 30, 60, 110, mp.inf])
        alt = 0. if psi < 1.5 else 1.14
        assert abs(rotate(psi/2)-rotate(alt)) < mp.mpf("1e-42")
    print("XXXI–XXXII: polynomial ray, rational jets at zero and ray rotations: PASS")


if __name__ == "__main__":
    scalar()
    levels()
    saddle()
    continuations()
    print("Finite checks only. No verification of uniform operator estimates.")
