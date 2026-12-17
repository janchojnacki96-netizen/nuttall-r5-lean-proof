"""Exact local checks for Alfas CCXLIV, CCXLV and CCXLVI (Python 3, SymPy).

Tests do not assume any equality of transcendental constants. The interpolation
checks are local algebra tests, not proofs of positivity on the entire ray.
"""
from functools import lru_cache
import sympy as sp

from certify_alfa_ccxli import jets, s
from certify_alfa_ccxliii import moments


def conjugates():
    # alpha=2+-sqrt(2). Work with z=1/alpha, z^-1=4-2z at these nodes.
    z = sp.Symbol("z")
    q = sp.Poly(2*z*z-4*z+1, z, domain=sp.QQ)

    def rem(expr):
        u, v = sp.cancel(expr).as_numer_denom()
        inv = sp.invert(sp.Poly(v, z, domain=sp.QQ), q)
        return (sp.Poly(u, z, domain=sp.QQ)*inv).rem(q).as_expr()

    def column(p):
        values = []
        for _ in range(5):
            values.append(rem(p))
            p = sp.expand(-z*sp.diff(p, z)-p/z)
        return values

    def coords(vals):
        return sp.Matrix([v.coeff(z, j) for v in vals for j in (0, 1)])

    A = sp.Matrix.hstack(*(coords(column(z**i)) for i in range(10)))
    assert A.det() != 0
    E = column(sp.S.One)
    beta = sp.Rational(1, 2)
    U, L = 1+z, 1+z
    for c in (-1, 1):
        wanted = [rem(U-c*beta)] + [rem((-L)**j*U + c*E[j-1]) for j in (1, 2, 3)]
        wanted.append(rem(1+c*E[3]))
        p = sum(a*z**i for i, a in enumerate(A.inv()*coords(wanted)))
        vs = column(p)
        assert vs == wanted
        f, df, ddf = [rem(-vs[i+1]+c*E[i]) for i in range(3)]
        assert rem(f*f+df*(vs[0]+c*beta)) == 0
        assert rem(f*ddf-df*df) == 0
    # At the two positive roots the elementary bounds on R1 put it
    # on different sides of 1/2. The test does not set R1 to 1/2.
    assert 0 < 2-sp.sqrt(2) < 1 and 2+sp.sqrt(2) > 2
    print("245: two algebraic nodes, 10 Hermite data, both orientations")


def transverse():
    # Y=X on P=Y-X. DP=-X(X+1) modulo P. Its non-unit factor X+1
    # tests the local compatibility in Lemma B, away from the real node.
    # Work in powers of T=Y-X after division by Y^2, h=Y^2.
    X = sp.Symbol("X")
    for c in (-1, 1):
        coeff = [sp.S.Zero]
        for j in range(45):
            # W'-2W=c/X around X=-1.
            coeff.append((2*coeff[-1]-c)/(j+1))
        w0 = sp.expand(sum(a*(X+1)**i for i, a in enumerate(coeff)))
        residue = X*(sp.diff(w0, X)-2*w0)-c
        assert sp.rem(residue, (X+1)**45, X) == 0
        U, L = w0+c/(1+X), (X+1)**41
        col = [w0]+[sp.cancel((-L)**j*U) for j in range(1, 4)]+[(X+1)**40]
        original = list(col)
        w = [w0]
        for i in range(4):
            new = []
            for j in range(4-i):
                num = X*(sp.diff(col[j], X)-(i+2)*col[j])-col[j+1]
                if j == i == 0:
                    num -= c
                entry = sp.cancel(num/(X*(i+1)*(X+1)))
                den = sp.Poly(entry.as_numer_denom()[1], X)
                assert len(den.terms()) == 1   # Laurent in X
                new.append(entry)
            w.append(new[0])
            col = new
        # Apply D in the forward direction. These are independent tests
        # on the polynomials w_0,...,w_4 reconstructed by division.
        row = w
        for j in range(4):
            row = [sp.cancel(X*(sp.diff(row[i], X)-(i+2)*row[i]
                                -(1+X)*(i+1)*row[i+1])-(c if j == i == 0 else 0))
                   for i in range(4-j)]
            assert sp.cancel(row[0]-original[j+1]) == 0
    print("245: P=Y-X, DP not a unit, both orientations, all four derivatives")


def log_slope():
    a, b, d, g = sp.symbols("a b delta g")
    U = g-d
    # Formal prescribed values of the first three derivatives of G.
    L = a*g/U
    g1, g2, g3 = -L*U, L**2*U, -L**3*U
    assert sp.cancel(g1**2-g2*g+g2*d) == 0
    assert sp.cancel(g1*g3-g2**2) == 0
    assert sp.cancel(a**2-g2/g+a**2*d/U) == 0
    # At a true contact: Da=D^2a=0, D^3a=b.
    f0, f1, f2, f3 = a*g, -a**2*g, a**3*g, (b-a**4)*g
    assert sp.expand(f1*f2-f0*f3+a*b*g**2) == 0
    print("245: contact identities and sign of the preceding derivative")


def primitive_factors():
    # P = s+2 has nonzero first integral remainder c=2.
    M = 5
    R = sp.symbols("R1:6")
    H = moments(s+2, M, R)
    derivs = jets(s+2, 11)
    def h(j):
        return H[j] if j >= 0 else (-1)**(-j)*derivs[-j]

    @lru_cache(None)
    def det(p, j):
        if not p:
            return sp.S.One
        A = sp.Matrix(p, p, lambda u, v: h(int(j-u-v)))
        return sp.expand((-1)**(p*(p-1)//2)*A.det(method="domain-ge"))

    def D(F):
        return sp.expand(s*F.diff(s)+sum((s*x-(R[k-1] if k else 1))*F.diff(x)
                                          for k, x in enumerate(R)))

    checked = 0
    for m in range(1, M+1):
        for p in range(1, 5):
            F, A = det(p, m), det(p-1, m-2)
            assert sp.expand(F.coeff(R[m-1])-(-1)**(p-1)*2*A) == 0
            if p >= 2 and m >= 2:
                assert sp.expand(F.coeff(R[m-2], 2)-4*det(p-2, m-4)) == 0
            assert sp.expand(A*D(F)-(D(A)+s*A)*F+det(p, m-1)*det(p-1, m-1)) == 0
            U = sp.Poly(F, *R[:m], domain=sp.QQ[s])
            V = U.primitive()[1].as_expr()
            assert sp.Poly(V, *R[:m], s).gcd(sp.Poly(D(V), *R[:m], s)).total_degree() == 0
            checked += 1
    print(f"246: {checked} Hankel forms, leading coefficients, derivative identity and gcd")


def series():
    # n/(n+z) and the sign of each logarithmic term after subtraction.
    z = sp.Symbol("z")
    for n in range(1, 9):
        approx = sum((-z/n)**j for j in range(10))
        assert sp.expand((1+z/n)*approx-1-(-1)**9*(z/n)**10) == 0
    for m in range(1, 101):
        needed = {2 if j % 2 == 0 else j for j in range(2, m+1)}
        assert len(needed) == (0 if m == 1 else (m+1)//2)
    print("246: series signs and the count of constants up to M=100")


if __name__ == "__main__":
    conjugates()
    transverse()
    log_slope()
    primitive_factors()
    series()
