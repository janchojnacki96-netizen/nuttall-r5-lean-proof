"""Alfa CX–CXII: exact quotient, collisions and parity. Run without -O."""
from itertools import product
import sympy as sp

v, z, x = sp.symbols("v z x")
c = 2


def residue(h, R):
    return sp.rem(h, R, v)


def coeff(h, s):
    return sp.Matrix([sp.expand(h).coeff(v, i) for i in range(s)])


def apply_A(p):
    return sp.expand((x-c)*p-x*sp.diff(p, x))


def physical(R):
    p = 0
    for a in sp.Poly(R, v).all_coeffs():
        p = apply_A(p)+a
    return p


def check():
    count = 0
    for roots in [[-3], [-3, -3], [-3, -3, -3, 0],
                  [sp.I, -sp.I, 0, 0], [1, 1, -2, 0],
                  [-3+sp.Rational(1, 10**18), -3-sp.Rational(1, 10**18)],
                  [0, sp.I/71, -sp.I/71, -3]]:
        s = len(roots)
        R = sp.expand(sp.prod(v-u for u in roots))
        p = physical(R)
        assert sp.expand(sum(p.coeff(x, i)*sp.rf(v+c, i)
                             for i in range(s+1))-R) == 0
        # A polynomial with the same simple zero at -3 as reciprocal gamma.
        h = (v+3)*(v**4+v+1)
        w = residue(h, R)
        A = sp.Matrix.hstack(*(coeff(residue(v**(i+1), R), s)
                                for i in range(s)))
        O = sp.Matrix.vstack(*((A**i)[-1, :] for i in range(s)))
        assert O.det() == (-1)**(s*(s-1)//2)
        basis = [sp.expand(sp.rf(v+c, i)) for i in range(s-1)]
        for m in range(10):
            assert sp.expand(w-residue(v**m*h, R)) == 0
            C = sp.Matrix.hstack(*(coeff(f, s) for f in basis+[w]))
            assert C.det() == coeff(w, s)[-1]
            for u in set(roots):
                for i in range(roots.count(u)):
                    assert sp.expand(sp.diff(v**m*h-w, v, i).subs(v, u)) == 0
            if roots == [-3, -3]:
                assert sp.expand(w-(-3)**m*79*(v+3)) == 0
            w = residue(v*w, R)
            count += 1
    assert physical((v+3)**2-z**2) == x**2+x+1-z**2
    assert physical(v**2*(v+3)) == x**3-6*x**2+4*x+4
    # Compare both sides of (49.2) for m=0 by direct Wronskians.
    direct = 0
    for R, j in product([v**2+1, (v+3)**2, v**2*(v+3),
                         (v+3)**2-sp.Rational(1, 10**20)], range(1, 8)):
        s = sp.degree(R, v)
        def wronskian(p):
            derivatives = [p]
            for _ in range(2*j-2):
                derivatives.append(apply_A(derivatives[-1]))
            return sp.Matrix(j, j, lambda i, l:
                             derivatives[i+l].subs(x, 10)).det()
        cols = []
        for b in range(s):
            h = (-1)**j*sum(sp.binomial(j, i)*(-10)**(j-i)*sp.rf(c+v, i+b)
                            for i in range(j+1))
            cols.append(coeff(residue(h, R), s))
        assert wronskian(physical(R)) == wronskian(sp.Integer(1))*sp.Matrix.hstack(*cols).det()
        direct += 1
    print("PASS", count, "quotient steps and", direct, "exact Wronskians")


if __name__ == "__main__":
    check()
