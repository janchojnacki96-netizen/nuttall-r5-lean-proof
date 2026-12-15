"""Finite tests of the shifted Taylor disk from Stage 85.

The test phases are polynomials with the derivative scaling in section 1.
The sampled inequalities are diagnostic only. This is not interval arithmetic.
Requires Python 3 and SymPy. Run without python -O.
"""

from cmath import exp as cexp
from math import exp, log, pi

import sympy as sp

if not __debug__:
    raise SystemExit("Run Python without -O")


def identities():
    B, u, v = sp.symbols("B u v", real=True, nonzero=True)
    a = B*u/v
    N = sp.simplify((sp.I*B-a)*(u+sp.I*v))
    assert sp.im(N) == 0
    assert sp.simplify(N+B*v+a*u) == 0
    x, y = sp.symbols("x y", real=True)
    contour = -4*(x*x-y*y)
    assert sp.expand(contour.subs(y*y, B*B+2*a*x-x*x)
                     - (4*B*B+8*a*x-8*x*x)) == 0
    t = sp.symbols("t", real=True)
    assert sp.integrate((1-2*t)**2-2*t*(1-t), (t, 0, sp.Rational(1,2))) == 0
    print("Stationarity, quadratic part and vanishing second trace: OK")


def sample(ell, coeff):
    # All log-moduli and coefficients are divided by c.
    A, K = exp(ell), exp(2*ell/3)
    B = K/ell
    c2, c3, c4 = coeff

    def L(t):
        return (-4+c2/K)*t**2+c3*t**3/K+c4*t**4/(A*K)

    def Lp(t):
        return 2*(-4+c2/K)*t+3*c3*t**2/K+4*c4*t**3/(A*K)

    u, v = Lp(1j*B).real, Lp(1j*B).imag
    a = B*u/v
    N = -B*v-a*u
    R = abs(1j*B-a)
    H0 = L(1j*B).real
    C0 = 2
    assert abs(a)/B <= C0/ell
    gamma, lam = 1-2*C0/ell, 1.e-4

    def guard(t):
        terms = [(B+2+sign*1j*t)**gamma for sign in (-1, 1)]
        assert all(w.real > 0 for w in terms)
        return sum(cexp(-lam*w) for w in terms)

    def circle(t):
        x = t.real
        g = guard(t)
        assert abs(g) <= 2+1.e-10
        assert L(t).real <= H0-7*x*x+1.e-11*B**2
        return H0-L(t).real+1.e4*g.real

    gap = min(circle(a+R*cexp(2j*pi*i/4000)) for i in range(4000))
    gap = min(gap, circle(1j*B), circle(-1j*B))
    assert gap >= 1000
    inner = float("inf")
    for x in (-2., -1., 0., 1., 2.):
        for i in range(-4000, 4001):
            t = x+1j*(i*B/400)
            if abs(t-a) <= R:
                assert guard(t).real >= 0
            d = max(.1, abs(t-a)/R)
            inner = min(inner, L(t).real-H0-N*log(d))
    assert inner >= -100
    print(f"ell={ell:2d} c3={c3:6.2f} a/B={a/B: .5f} "
          f"sampled gap={gap:9.2f} min difference={inner:9.4f}")


if __name__ == "__main__":
    identities()
    for ell in (16, 20, 24):
        for coeff in ((-8/3,8/3,-1), (2,-3,1), (0,0,0)):
            sample(ell, coeff)
