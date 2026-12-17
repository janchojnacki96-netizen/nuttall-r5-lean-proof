"""Exact local tests for XXXIII and finite checks for XXXIV–XXXV, Python 3 + SymPy."""
from math import factorial, expm1, log1p
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")


def sign(p):
    return (-1)**(p*(p-1)//2)


def hankel(coeff, p):
    return sp.Matrix(p, p, lambda i,j: coeff[i+j]).det(method="bareiss")


def powers():
    for x in (-sp.Rational(5,2), -sp.Rational(1,3), sp.Rational(17,4)):
        for p in range(1, 10):
            val = hankel([sp.ff(x, i) for i in range(2*p-1)], p)
            assert val == sign(p)*sp.prod(factorial(i)*sp.ff(x,i) for i in range(p))
    print("XXXIII: 27 exact falling factorial identities: PASS")


def edge():
    # A polynomial truncation of (1+t)*exp(-t), with or without a
    # later perturbation in degree d. Its first two signed minors
    # at zero are positive. All larger available ones vanish by design.
    count = 0
    for n, d in [(2,None),(3,None),(4,None),(8,None),(10,8),(10,9),(10,10),
                 (9,7),(9,9),(12,9)]:
        beta = n+sp.Rational(1,2)
        r = n-2+4
        a = [(-1)**j*(1-j) for j in range(n+1)]
        if d is not None:
            a[d] += factorial(d)
        initial = [sign(p)*hankel(a,p) for p in range(1,n//2+2)]
        assert initial[:2] == [1,1] and not any(initial[2:])
        t = sp.Rational(1,10**24)
        for c in (-1,1):
            # Scale g^(j) by t^j for the exact determinant.
            y = [sum(a[i]*t**i/factorial(i-j) for i in range(j,n+1))
                 + c*sp.ff(beta,j)*t**beta for j in range(2*r-1)]
            for p in range(3,r+1):
                det = sign(p)*hankel(y,p)
                assert det != 0
                if det < 0:
                    break
            else:
                raise AssertionError((n,d,c))
            count += 1
    print("XXXIII: exact examples with both signs and missing leading minors:", count, "PASS")


def small_k():
    # Elementary inequalities used to extend the small-size proof.
    total = 0
    for k in (.125, .35, .5, .95, 1., 1.5, 2.):
        for B in (50.,500.,5000.):
            for frac in (-1.,-.9,-.5,-.05,-.001,.001,.1,1.,10.,100.):
                y = k*B*frac
                psi = -B if frac == -1 else B*expm1(k*log1p(frac))
                if frac < 0:
                    assert abs(psi) <= abs(y)*max(1.,1/k)*(1+1e-10)
                if psi < 690:
                    assert expm1(psi) > y
                ratio = (1-(1+min(0.,frac))**k)/(-min(0.,frac)) if frac < 0 else k
                assert ratio <= max(1,k)+1.e-10
                total += 1
    print("XXXIV: small-size phase and real bounds:", total, "PASS")


def theta():
    # Two derivatives at zero and the bounds of XXXV, entirely rational.
    x = sp.symbols("x")
    p = x*(2*x-3)
    for _ in range(2):
        p = sp.expand(p+4*x*(sp.diff(p,x)-p))
    assert p == sp.expand(x*(32*x**3-224*x**2+330*x-75))
    a, b, e = (sp.Rational(i,10) for i in (31,32,27))
    # pi/4 = atan(1/2)+atan(1/3).
    def lower(y):
        return y-y**3/3
    def upper(y):
        return lower(y)+y**5/5
    assert a < 4*sum(lower(sp.Rational(1,j)) for j in (2,3))
    assert b > 4*sum(upper(sp.Rational(1,j)) for j in (2,3))
    assert sum(sp.Rational(1,factorial(j)) for j in range(6)) > e
    assert sum(b**j/factorial(j) for j in range(13))+b**12/factorial(12) < 27
    assert 32*b**3-224*a**2+330*b-75 < -120
    first = 32*b**4*2**8/e**12
    ratio = sp.Rational(3,2)**8/e**15
    assert first < sp.Rational(58,10) and ratio < sp.Rational(1,1000)
    assert first/(1-ratio) < 6 < sp.Rational(360,27)
    print("XXXV: derivative polynomial and rational bounds for Phi''(0)<0: PASS")


if __name__ == "__main__":
    powers()
    edge()
    small_k()
    theta()
    print("Finite checks only. No verification of uniform sign bounds.")
