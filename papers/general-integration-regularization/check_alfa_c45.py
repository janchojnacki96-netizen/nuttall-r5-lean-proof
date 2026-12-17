"""Exact checks for Alfas CCXXXVIII--CCXL. Run with Python 3 and SymPy.

The whole half-line in (238.3) is certified. The other sections check
selected algebraic steps. No floating-point sample certifies a sign.
"""
from itertools import permutations, product
from math import comb, factorial
from fractions import Fraction as Q

import sympy as sp

s, R, lam = sp.symbols("s R lam")


def eps(p):
    return (-1) ** (p * (p - 1) // 2)


def jet(g, count):
    # e^s D^j(e^-s g), with D = s d/ds and R = R_1.
    entries = [g]
    for _ in range(count - 1):
        u = entries[-1]
        entries.append(sp.expand(s * (u.diff(s) - u) + (s * R - 1) * u.diff(R)))
    return entries


def det(entries, p):
    return sp.expand(eps(p) * sp.Matrix(p, p, lambda i, j: entries[i+j]).det())


def positive_on_ray(expr):
    num, den = sp.cancel(expr).as_numer_denom()
    for part in (num, den):
        q = sp.Poly(part, s, domain=sp.QQ)
        assert q.eval(1) > 0
        assert q.eval(sp.Rational(99, 100)) > 0
        assert q.count_roots(sp.Rational(99, 100), sp.oo) == 0


def example():
    H = s**2 + 2*s + 8 + 9/s + (s-1)**8 / 2**26
    P = s**3 + 6*s + 8 + 9/s + s*(s-1)**7*(s-9) / 2**26
    g = jet(H - R, 6)
    f = jet(P, 5)
    assert all(sp.expand(x + y) == 0 for x, y in zip(g[1:], f))
    assert sp.series(sp.exp(-s)*P, s, 0, 1).removeO().coeff(s, 0) == -1
    positive_on_ray(s*P)
    for p in (2, 3):
        U = sp.Poly(sp.expand(s**p * det(g, p)), R)
        assert U.degree() == 1
        a, b = [sp.Poly(U.nth(i), s, domain=sp.QQ) for i in (0, 1)]
        factor = (s-1)**(2*(p-2))
        assert sp.expand(a.gcd(b).monic().as_expr() - s**(p-1)*factor) == 0
        for bound in (1/(s+1), 1/s):
            positive_on_ray(U.as_expr().subs(R, bound) / factor)
    witness = (s**3 * det(f, 3)).subs(s, 22)
    assert witness == -sp.Rational(11329053445547112640651587590421198029733,
                                   295147905179352825856)
    print("238: 5 ray tests, exact double zero, level 0 witness at s=22")


def test_seeds():
    # Toda after factoring e^(-p*s). Polynomial coefficients in u=s-1.
    cases = [(3, 4), (4, 5), (5, 8), (6, 13), (7, 20), (8, 29), (9, 40)]
    count = 0
    for r, d in cases:
        assert d >= r+1 and (d-r+1) % 2 == 0
        prev = sp.Poly(1, s)
        f = sp.Poly((s-1)**d, s)
        for p in range(1, r):
            nxt = (s**2*f.diff()**2 - f*(s*f.diff()+s**2*f.diff().diff())
                   + p*s*f**2).exquo(prev)
            assert nxt.LC() > 0 and min(nxt.shift(1).all_coeffs()) >= 0
            if r <= 4:
                assert sp.expand(nxt.as_expr()-det(jet((s-1)**d, 2*p+1), p+1)) == 0
            prev, f = f, nxt
            count += 1
    print(f"239: {count} positive seed determinants on s>1, ranks 3..9")
    return cases


def taylor_determinants(derivs, size, order):
    """Truncated signed Hankel determinants from Toda at a regular point.

    Use derivatives, not Taylor coefficients. Solve A*B=C successively.
    Only the input formal jets are tested, not the physical initial moments.
    """
    prev = [1] + [0]*(len(derivs)-1)
    f = derivs
    for p in range(1, size):
        assert prev[0] != 0
        nxt = []
        for n in range(len(f)-2):
            t = sum(comb(n, k)*(f[k+1]*f[n-k+1]-f[k]*f[n-k+2])
                    for k in range(n+1))
            t -= sum(comb(n, k)*nxt[k]*prev[n-k] for k in range(n))
            assert t % prev[0] == 0
            nxt.append(t // prev[0])
        prev, f = f, nxt
    assert len(f) == order+1
    return prev[0], f


def test_contact(cases):
    count = 0
    for r, d in cases:
        for m in range(1, r-1):
            # x=log(s/a), a=1. Scale all jets by e. At x=0, h^(d)=d!.
            # Higher derivatives may be chosen arbitrarily for the leading term.
            kmax = d+2*r-2
            data = [0]*d + [factorial(d)] + list(range(1, kmax-d+1))
            indices = list(range(1, r-m)) + [0]*m
            for j, N in enumerate(indices, start=1):
                out = [factorial(j+1)+j**4]
                for i in range(kmax-j):
                    out.append(-data[i]-N*out[-1])
                data = out
                if j in (r-2, r-1):
                    e = d-j
                    base, vals = taylor_determinants(data[:d+j+1], j+1, e)
                    assert base != 0 and vals[:e] == [0]*e
                    assert vals[e] == base * factorial(d)
                    assert (e % 2 == 0) == (j == r-1)
                    count += 1
    print(f"239: {count} exact multiplicity and leading coefficient checks on formal jets")


def falling(x, n):
    y = Q(1)
    for j in range(n):
        y *= x-j
    return y


def test_two_powers():
    # Laplace expansion by the last two columns, (239.4).
    pairs = 0
    for r, e in product(range(3, 15), (2, 4, 10, 30)):
        k = r-2
        d = r-1+e
        n = d+2
        while (n-d)**2 <= 2*(n+d-2*k):
            n += 2
        P, Q0 = n-k, d-k
        assert eps(k+2) == -eps(k)
        ratio = falling(n, k) / falling(d, k)
        def entry(i):
            return (falling(n, i)+ratio*falling(d, i)) / falling(n, k)
        a, b, c = [entry(k+i) for i in range(3)]
        assert a == 2 and b == P+Q0
        assert b*b-a*c == 2*(P+Q0)-(P-Q0)**2 < 0
        for i in range(k+2):
            for j in range(i+1, k+2):
                cost = (n-i)+(n-j-1)
                assert cost >= 2*P-2
                assert (cost == 2*P-2) == ((i, j) == (k, k+1))
        pairs += 1
    print(f"239: {pairs} two-power sign and cofactor checks")


def endpoint_checks():
    # Compare (240.3) with the full permutation expansion at the leading power.
    count = 0
    for p in range(2, 7):
        perms = [(v, (-1)**sum(v[i] > v[j] for i in range(p) for j in range(i+1, p)))
                 for v in permutations(range(p))]
        for k, m in product([Q(1, 2), Q(2, 3), Q(3, 5)], range(2*p+1)):
            a = m+k
            j = min(p, m//2+1)
            rho = sum((2*i-a for i in range(j, p)), Q(0))
            cost = [max(Q(0), i-a) for i in range(2*p-1)]
            values = [Q(factorial(i+1)) if i <= m else 3*falling(a, i)
                      for i in range(2*p-1)]
            ans = Q(0)
            for v, sign in perms:
                power = sum(cost[i+h] for i, h in enumerate(v))
                assert power <= rho
                if power == rho:
                    assert all((i < j) == (h < j) for i, h in enumerate(v))
                    coeff = Q(sign)
                    for i, h in enumerate(v):
                        coeff *= values[i+h]
                    ans += coeff
            lo = sp.Matrix(j, j, lambda i, h: factorial(int(i+h+1))).det()
            hi = sp.Matrix(p-j, p-j, lambda i, h: falling(a, int(2*j+i+h))).det()
            assert ans != 0 and ans == lo * 3**(p-j) * hi
            count += 1
    print(f"240: {count} normalized endpoint coefficients, ranks 2..6")


def line_example():
    W = det(jet(1+lam*s, 3), 2)
    assert sp.expand(W - s*((1+lam*s)**2-lam)) == 0
    assert sp.resultant(W, W.diff(s), lam) == 4*s**5
    assert sp.solve(W.subs(s, sp.Rational(3, 16)), lam) == [sp.Rational(16, 9), 16]
    G = jet(R+lam, 3)
    assert sp.expand(det(G, 2) - (1+s*lam)**2 - s*(lam-1-s*lam)*(R+lam)) == 0
    assert sp.expand(det(G, 2).subs(R, 1/s) - lam*(1+s*lam)) == 0
    print("240: resultant 4*s**5, two exceptional candidates, both resolved")


if __name__ == "__main__":
    example()
    test_contact(test_seeds())
    test_two_powers()
    endpoint_checks()
    line_example()
