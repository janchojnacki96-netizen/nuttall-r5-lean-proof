"""Finite checks for the shifted inverse Laplace weight.
SymPy verifies algebra. mpmath checks a single rational example numerically.
No estimates of the integer threshold follow from these finite tests.
"""
import sympy as sp
import mpmath as mp

if not __debug__:
    raise SystemExit("Run without -O")


def identities():
    b, xi, X, lam = sp.symbols("b xi X lam", positive=True)
    shift = (X**2 - xi**2) / (2*xi)
    Y = sp.symbols("Y", real=True)
    x = xi * (sp.sqrt(1 + 2*Y/xi) - 1)
    assert sp.simplify(x.subs(Y, shift) - (X - xi)) == 0
    assert sp.simplify(x.diff(Y).subs(Y, shift) - xi/X) == 0
    intercept = b**2 * xi/(2*lam) - b*xi + lam*xi/2
    excess = X**2 * (lam - b*xi/X)**2 / (2*xi*lam)
    assert sp.cancel(intercept + lam*shift - b*(X - xi) - excess) == 0
    print("Center, slope and tangent gap: exact")


def example():
    s, Y = sp.symbols("s Y", positive=True)
    k = 2
    R = ((1-s)/(1+s))**3 / (1+s/2)**3
    shift = -R.diff(s).subs(s, 0)
    assert shift == sp.Rational(15, 2)
    assert sp.diff(R*sp.exp(shift*s), s).subs(s, 0) == 0
    transform = sp.factorial(k)*R/s**(k+1)
    # Exact inverse transform via residues. All three poles have order 3.
    P = sum(sp.residue(transform*sp.exp(s*Y), s, c) for c in (0,-1,-2))
    assert sp.simplify(sp.laplace_transform(P, Y, s, noconds=True)-transform) == 0
    print("One shifted rational weight, d0=15/2. Transform pair: exact")
    P, transform = (sp.lambdify(z, f, "mpmath") for z,f in ((Y,P),(s,transform)))
    mp.mp.dps = 35
    for y in (mp.mpf(3), mp.mpf(10)):
        sigma = mp.mpf(1)/3
        def integrand(v):
            z = mp.mpc(sigma, v)
            return mp.re(mp.exp(z*y)*transform(z))
        check = mp.quadosc(integrand, [0, mp.inf], omega=y) / mp.pi
        assert abs(check - P(y)) < mp.mpf("1e-27")
        print("Bromwich integral Y=%d, error below 1e-27" % y)


if __name__=="__main__":
    identities()
    example()
