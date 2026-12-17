"""Exact ray certificates for levels 0 and 1 of a Laurent input.

Requires SymPy. The coefficient list starts at --lowest, then increases
by one for each entry. Integers and ratios only. No user expressions.
Run without arguments for regression tests. No result depends on floats.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
from math import factorial
import sympy as sp

s, R, x = sp.symbols("s R x")


def poly(expr):
    return sp.Poly(expr, s, domain=sp.QQ)


def ray(q, A):
    """Polynomial nonnegative on [A,infinity), strictly positive on (A,infinity)."""
    if q.is_zero:
        return True, False
    if q.LC() < 0:
        return False, False
    linear = poly(s - A)
    while q.eval(A) == 0:
        q = q.exquo(linear)
    strict = True
    for part, mult in q.sqf_list()[1]:
        if part.count_roots(A, sp.oo):
            if mult % 2:
                return False, False
            strict = False
    return True, strict


@lru_cache(None)
def integrate_power(j):
    # e^s I(e^-s s^j)
    if j == 0:
        return R
    if j > 0:
        return factorial(j-1)*sum(s**i/factorial(i) for i in range(j))
    # I(e^-s s^-l)=(e^-s s^-l-I(e^-s s^(1-l)))/l
    return (s**j-integrate_power(j+1))/(-j)


def jets(P, count):
    data = [P]
    for _ in range(count-1):
        p = data[-1]
        data.append(sp.expand(s*(p.diff(s)-p)))
    return data


def hankel(entries, p, shift):
    # All entries in a row have already been multiplied by exp(s).
    M = sp.Matrix(p, p, lambda i, j: sp.expand(entries[i+j]*s**shift))
    return (-1)**(p*(p-1)//2)*M.det(method="domain-ge")


@lru_cache(None)
def bounds(n):
    """Return l,u,d with l/d < R_1 < u/d and d>0 on s>0."""
    L = sp.laguerre(n, x)
    q = sp.Poly(sp.expand(L**2 - L.subs(x, -s)**2), x, domain=sp.QQ[s])
    diff = q.exquo(sp.Poly(x+s, x, domain=sp.QQ[s]))
    J = sum(c*factorial(j) for (j,), c in diff.terms())
    den = poly(s*L.subs(x, -s)**2)
    lo = poly(-s*J)
    return lo, lo+1, den


def certify(A, r, lowest, coefficients, max_n=4):
    """Return (verdict, proof log). A and coefficients are exact QQ data."""
    A = sp.Rational(A)
    if A <= 0 or r < 1 or max_n < 0 or not coefficients:
        raise ValueError("Require A>0, r>=1, max_n>=0 and a nonempty coefficient list")
    terms = [(lowest+i, sp.Rational(c)) for i, c in enumerate(coefficients) if c]
    shift = max(0, -lowest)
    P = sp.expand(sum(c*s**j for j, c in terms))
    F = poly(P*s**shift)
    if F.eval(A) <= 0 or not ray(F, A)[1]:
        raise ValueError("Input is not strictly positive on the closed ray")
    data = jets(P, 2*r-1)
    log = []
    for p in range(2, r+1):
        ok = ray(poly(hankel(data, p, shift)), A)[int(p < r)]
        log.append((0, p, "pass" if ok else "fail"))
        if not ok:
            break
    else:
        return "m=0", log
    G = sp.expand(sum(c*integrate_power(j) for j, c in terms))
    if sp.expand(s*(G.diff(s)-G)+(s*R-1)*G.diff(R)+P) != 0:
        raise ArithmeticError("Primitive identity failed")
    first = [G] + [-p for p in data]
    pending = False
    for p in range(2, r+1):
        U = sp.Poly(hankel(first, p, shift), R)
        if U.degree() > 1:
            raise ArithmeticError("Expected affine dependence on R_1")
        a, b = poly(U.nth(0)), poly(U.nth(1))
        common = a.gcd(b).monic()
        if p < r and not ray(common, A)[1]:
            log.append((1, p, "lower determinant has an interior zero"))
            return "m>=2", log
        if b.is_zero:
            ok = ray(a, A)[int(p < r)]
            log.append((1, p, "exact pass" if ok else "exact fail"))
            if not ok:
                return "m>=2", log
            continue
        b_plus = poly(sum(c*s**j for (j,), c in b.terms() if c > 0))
        for n in range(max_n+1):
            lo, hi, den = bounds(n)
            v = a*den+b*lo
            if ray(v, A)[0] and ray(v+b*(hi-lo), A)[0]:
                log.append((1, p, "pass", n))
                break
            if not ray(v+b_plus*(hi-lo), A)[0]:
                log.append((1, p, "negative value", n))
                return "m>=2", log
        else:
            pending = True
            log.append((1, p, "unresolved", max_n))
    return ("unresolved" if pending else "m=1"), log


def regression():
    for n in range(7):
        lo, hi, den = bounds(n)
        assert hi-lo == poly(1) and min(den.all_coeffs()) >= 0
        # The gap is 1 / (s L_n(-s)^2). Check the normalization independently.
        terms = sp.Poly(sp.laguerre(n, x)**2, x).terms()
        assert sum(c*factorial(j) for (j,), c in terms) == 1
    assert ray(poly((s-1)**3), 1) == (True, True)
    assert ray(poly((s-2)**2), 1) == (True, False)
    assert ray(poly((s-1)*(s-2)), 1) == (False, False)
    for L, want in [(0, "m=0"), ("16/9", "m=0"), (2, "m=1"),
                    (8, "m=1"), (16, "m=0"), (20, "m=0")]:
        result, _ = certify("3/16", 2, 0, [1, L])
        assert result == want, (L, result)
    p = 9+8*s+6*s**2+s**4+s**2*(s-1)**7*(s-9)/2**26
    data = list(reversed(poly(p).all_coeffs()))
    for A in ["99/100", "999999999999999999999/1000000000000000000000", 1]:
        result, log = certify(A, 3, -1, data, 3)
        print(A, result, log)
        assert result == "m=1"
    result, log = certify("1/2", 4, 0, [1, 2], 0)
    assert result == "unresolved", log
    result, log = certify("1/2", 4, 0, [1, 2], 1)
    assert result == "m=1", log
    result, log = certify("1/2", 2, 0, [1, 0, 0, 0, 1], 0)
    assert result == "m>=2", log
    print("241: all regressions passed")


def rational(value):
    x = Fraction(value)
    return sp.Rational(x.numerator, x.denominator)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--A", type=rational)
    cli.add_argument("--rank", type=int, default=3)
    cli.add_argument("--lowest", type=int, default=0)
    cli.add_argument("--max-n", type=int, default=4)
    cli.add_argument("--coeff", nargs="+", type=rational)
    args = cli.parse_args()
    if args.A is None and args.coeff is None:
        regression()
    elif args.A is None or args.coeff is None:
        cli.error("Supply both --A and --coeff")
    else:
        verdict, evidence = certify(args.A, args.rank, args.lowest, args.coeff, args.max_n)
        print(verdict)
        for row in evidence:
            print(*row)
