"""Tests for III §§2–4. Python 3 and SymPy 1.14. Run without -O."""
from math import comb, factorial, prod

from sympy import I, Matrix, Poly, Rational, Symbol, expand

if not __debug__:
    raise RuntimeError("Run without -O")


q, w = Symbol("q"), Symbol("w")
# f(x)=sum c*x**a at x=1, with E=x*d/dx
terms = [(4, -2), (-2, 1), (3, 5), (1, 7), (2, 11), (4, 17), (1, 19)]


def falling(a, j):
    return prod(a - h*q for h in range(j))


def det(rows):
    return Matrix(rows).det(method="domain-ge")


def main():
    for r in range(2, 7):
        m = [expand(sum(c*falling(a, j) for c, a in terms))
             for j in range(2*r-1)]
        h = Matrix(r, r, lambda i, j: m[i+j])
        t = Matrix(r, r, lambda i, j: expand(falling(w, i)).coeff(w, j))
        k = Matrix(r, r, lambda i, j: sum(
            comb(i, l)*comb(j, l)*factorial(l)*q**l*m[i+j-l]
            for l in range(1, min(i, j)+1)))
        assert (t*h.subs(q, 0)*t.T - h - k).applyfunc(expand).is_zero_matrix
        p = Poly(det(h), q)
        d = (r-1)**2
        assert p.degree() == d
        assert p.LC() == m[0]*(-m[1])**(r-1)*prod(
            factorial(i)*factorial(i+1) for i in range(r-1))
        # Averaging modulo w**M + (1/3)**M gives the constant term.
        phi = Poly(sum(coef*(1+w)**j*(1-w)**(d-j)
                       for (j,), coef in p.terms()), w)
        for M in {4*(d//4+1), 4*((d+3)//4)}:
            rho = Rational(1, 3)
            avg = phi.rem(Poly(w**M+rho**M, w)).nth(0)
            corr = rho**d*(-1)**d*p.eval(-1) if M == d else 0
            assert avg+corr == p.eval(1)
        # Differentiate at u=0, x=exp(u) in the truncated series ring.
        for value in (0, 1, Rational(1, 2), 1+I):
            rows = [[[sum(c*a**b*prod(a - l*value for l in range(i+j))
                          for c, a in terms) for j in range(r+1)]
                     for i in range(r+1)] for b in range(3)]

            def D(n, i=-1, j=-1):
                return det([rows[int(h == i)+int(h == j)][h][:n]
                            for h in range(n)])

            f = D(r)
            df = sum(D(r, i) for i in range(r))
            ddf = sum(D(r, i, j) for i in range(r) for j in range(r))
            assert expand(f*(ddf-value*df)+value**2*r*(r-1)*f**2
                          -df**2-D(r-1)*D(r+1)) == 0
        print(f"r={r}, degree={d}, leading term, orbit, congruence, Toda OK")


if __name__ == "__main__":
    main()
