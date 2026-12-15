"""Finite checks for the rational test function.

Requires mpmath and sympy. These examples test exact algebra and
numerical contour integrals, not the asymptotic uniform estimates.
Run without python -O.
"""

import sympy as sp
import mpmath as mp

if not __debug__:
    raise SystemExit("Run Python without -O")


def identities():
    x, y, h, v = sp.symbols("x y h v", real=True)
    q = 1+2*h*sp.I*y-y*y
    assert sp.simplify(sp.expand_complex(q*q.conjugate())-
                       (1+2*(2*h*h-1)*y*y+y**4)) == 0
    for u in (1+v, 1/(1+v)):
        assert sp.simplify((u-1)**2/u-v*v/(1+v)) == 0
    z = x+sp.I*y
    # Substitute a=conjugate(z), v=s*z and |z|=1 after taking the real part.
    s = sp.symbols('s', real=True)
    H = sp.expand(z.conjugate()*(s*z)**2*(1+s*z.conjugate()))
    assert sp.simplify(sp.re(H)-s**2*(x*x+y*y)*(x+s*(x*x+y*y))) == 0
    print("Denominator, substitution and rotated phase identities: OK")


def rational():
    # k=2 and deg numerator=3>k. The double conjugate pair coalesces at -1.
    s, Y = sp.symbols("s Y", positive=True)
    R = (1+s**3/8)/(1+s)**4
    T = 2*R/s**3
    P = sp.inverse_laplace_transform(T, s, Y)
    assert sp.simplify(sp.laplace_transform(P, Y, s, noconds=True)-T) == 0
    print("Exact inverse transform:", P)
    return sp.lambdify(Y, P, "mpmath"), sp.lambdify(s, R, "mpmath")


def compare(P, R, q):
    xi0, gap, tau = mp.mpf("3"), mp.mpf(".3"), mp.mpf(".35")
    omega = tau+xi0/(2*q)
    a = gap/(2*q)
    direction = mp.conj(a)/abs(a)

    def integrand(Y):
        x = xi0*(mp.sqrt(1+2*Y/xi0)-1)
        return P(Y)*mp.exp(-omega*Y-a*x)

    def rotated(s):
        v = direction*s
        r = 1+v
        w1, w2 = omega+a*r, omega+a/r
        m = R(w1)/w1**3/r**mp.mpf('1.5')+R(w2)/w2**3/mp.sqrt(r)
        return m*mp.exp(-a*xi0*v*v/(2*r))*direction

    left = mp.quad(integrand, [0, 1, 4, 20, mp.inf])
    right = (2*mp.sqrt(a*xi0/(2*mp.pi))
             *mp.quad(rotated, [0, 1, 4, 20, mp.inf]))
    error = abs(left-right)/(1+abs(left))
    print("q =", q, "scaled difference =", mp.nstr(error, 5))
    assert error < mp.mpf("1e-25")


if __name__ == "__main__":
    mp.mp.dps = 44
    identities()
    P, R = rational()
    for q in (1, 2+3j, 1-5j, 1+10j):
        compare(P, R, mp.mpc(q))
