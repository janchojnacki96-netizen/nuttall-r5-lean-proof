"""Exact checks for CCXXI–CCXXII. Run without -O."""
from fractions import Fraction
from math import factorial
import sympy as sp
from check_alfa_ccx import r_bounds

u, s = sp.symbols("u s")
R = sp.Rational


def no_zero(poly, left, right=sp.oo):
    assert sp.Poly(poly, u, domain=sp.QQ).count_roots(left, right) == 0


def geometry():
    left, right = r_bounds(1, cut=60, n=240)
    assert Fraction(59, 100) < left < right < Fraction(3, 5)
    eps = R(1, 10**90)
    for d in (2, 3):
        l = R(1, 10)
        A = 1 if d == 2 else R(9, 10)
        Q = sp.series(sp.exp(u)*(1+u)**(-l), u, 0, d+1).removeO()
        Qd = Q.coeff(u, d)
        C = Q.coeff(u, d-1)+(1-l-d)*Qd
        assert C > R(1, 10) and Qd > 0
        assert min(sp.Poly(Q, u).all_coeffs()) > 0
        f0 = sp.expand((1+u)*(Q-Q.diff(u)))
        assert sp.expand(f0-l*Q-u**d*(C+Qd*u)) == 0
        assert Q.subs(u, 1) < 10
        for p in (Q, f0):
            no_zero(p-R(1, 100), A-1)
            assert p.subs(u, 0) > R(1, 100)
        Hp = sp.cancel((f0.diff(u)*Q-f0*Q.diff(u))/u**(d-1))
        no_zero(Hp, A-1)
        assert Hp.subs(u, 0) == d*C
        for q in (R(59, 100), R(3, 5)):
            for sign in (-1, 1):
                c = (-sign*q-4*sign-120)/24
                perturb = sp.expand(sign*u**4+(u+1)*(c*u**4+u**5))
                quot, rem = sp.div(perturb, u+1, u)
                moment = sum(quot.coeff(u, i)*factorial(i) for i in range(6))
                assert rem == sign and moment == -sign*q
                for p in (f0, Q, perturb):
                    assert sum(map(abs, sp.Poly(p, u).all_coeffs())) < 20
                f = f0+eps*perturb
                no_zero(f, A-1)
                assert f.subs(u, 0) == l
                G = sp.expand(f*f-f*(f.diff(u)+(1+u)*f.diff(u, 2))+
                              (1+u)*f.diff(u)**2)
                assert G.subs(u, 3) > 0
                no_zero(G, 3)
                assert G.subs(u, R(1, 100)) < 0
                assert sp.Poly(G, u).count_roots(0, 3) == d-1
                if d == 3:
                    assert G.subs(u, 0) == 0 and G.diff(u).subs(u, 0) < 0
                    no_zero(sp.cancel(G/u), A-1, 0)
                else:
                    assert G.subs(u, 0) < 0
                # e^(2a)*T_{2,1}(a) = -l^2*eps*sign*(R(1)-q)
                assert (f.diff(u)-f).subs(u, 0) == -l*l
                passed = (sign == 1) == (q == R(3, 5))
                print("d, q, sign, minimum", d, q, sign, 1 if passed else 2)
    assert 20*sum(sp.binomial(6, j)*factorial(j) for j in range(7)) < 10**6
    lower_bound = R(1, 3**26 * 100**2 * 10 * 6 * 5 * 10**12)
    assert lower_bound > 6*10**12*eps


def plucker():
    b = sp.symbols("b:12")
    def det(p, j, derivative=False):
        if not p:
            return 0 if derivative else 1
        return sp.Matrix([[b[i+k+j+int(derivative and i == p-1)]
                           for k in range(p)] for i in range(p)]).det(method="berkowitz")
    for p in range(1, 6):
        lhs = det(p, 0, True)*det(p-1, 2)-det(p, 0)*det(p-1, 2, True)
        assert sp.expand(lhs-det(p, 1)*det(p-1, 1)) == 0


def moment_forms():
    R1, R2 = sp.symbols("R1 R2")
    def integrate(poly):
        return sp.expand(sum(poly.coeff(s, j)*factorial(j-1)*
                        sum(s**i/sp.factorial(i) for i in range(j))
                        for j in range(1, sp.degree(poly, s)+1)))
    for P in (1+s**2, s**3+s, 1-3*s+4*s**3):
        Q1 = integrate(P)
        Q2 = integrate(Q1)
        c0, c1 = P.subs(s, 0), Q1.subs(s, 0)
        H = {2: Q2+c1*R1+c0*R2, 1: Q1+c0*R1, 0: P}
        for j in range(1, 6):
            H[-j] = sp.expand(s*(H[1-j]-H[1-j].diff(s)))
        def F(p, m):
            return (-1)**(p*(p-1)//2)*sp.Matrix(
                [[H[m-i-j] for j in range(p)] for i in range(p)]).det(method="berkowitz")
        for p in range(1, 5):
            result = sp.Poly(F(p, 2), R1, R2)
            assert set(result.monoms()) <= {(0, 0), (1, 0), (2, 0), (0, 1)}
            assert sp.expand(result.coeff_monomial(R2)-(-1)**(p-1)*c0*F(p-1, 0)) == 0


if __name__ == "__main__":
    geometry()
    plucker()
    moment_forms()
    print("PASS 8 minima, 5 polynomial identities, 12 second-level forms")
