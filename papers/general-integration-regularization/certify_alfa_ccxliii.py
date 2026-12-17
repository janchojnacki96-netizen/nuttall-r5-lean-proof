"""Exact multi-level certificates for f(t)=exp(-s)*P(s), s=A exp(t).
Requires Python 3, SymPy and certify_alfa_ccxli.py in the same directory.
Run without arguments for regression tests. All ray decisions are exact.
"""
import argparse
from functools import lru_cache
from itertools import product

import sympy as sp

from certify_alfa_ccxli import R, s, integrate_power, jets, poly, rational, ray


@lru_cache(None)
def envelopes(n, theta=sp.S.Zero):
    """Return a common denominator, lower numerators, error numerator."""
    if n < 1 or not 0 <= theta < 1:
        raise ValueError("n >= 1 and 0 <= theta < 1 required")
    x = poly(s)
    q = [poly(0)]*(n+1)
    q[n-1] = poly(1)
    for l in range(n-1, 0, -1):
        q[l-1] = ((x+2*l+1)*q[l]-(l+1)*q[l+1]).mul_ground(sp.Rational(1, l))
    den = x*((x+1)*q[0]-q[1])
    coeff = [sp.S.One]
    nums = [poly(0)]*n
    for l in range(n):
        for j, c in enumerate(coeff):
            if c:
                nums[j] += q[l].mul_ground(c)
        a = [sp.S.Zero] + coeff + [sp.S.Zero]
        coeff = [((theta+l)*a[j+1]+a[j])/(l+1) for j in range(l+2)]
    nums = tuple(x*u for u in nums)
    if x*(sum((v.mul_ground((1-theta)**i) for i, v in enumerate(nums)), poly(0))+n) != den:
        # The identity is s*(sum of the lower numerators + n) = den.
        raise ArithmeticError("Mass identity")
    return den, nums, n


def moments(P, m, symbols):
    """Scaled integrals H_i=e^s I^i f. Each integral shifts the previous R_j."""
    levels = [P]
    for i in range(m):
        v = sp.S.Zero
        for term in sp.Add.make_args(levels[-1]):
            coeff, monomial = term.as_coeff_Mul()
            if monomial in symbols:
                v += coeff * symbols[symbols.index(monomial)+1]
            else:
                exponent = monomial.as_powers_dict().get(s, 0)
                v += coeff * integrate_power(int(exponent)).subs(R, symbols[0])
        levels.append(sp.expand(v))
    return levels


def forms(P, r, m, shift):
    """Hankel polynomials in the moment variables with coefficients in QQ[s]."""
    symbols = sp.symbols(f"R1:{m+1}")
    H = moments(P, m, symbols)
    derivs = jets(P, 2*r-1)
    entries = [sp.expand(s**shift*((-1)**l*H[m-l] if l <= m
                                   else (-1)**m*derivs[l-m])) for l in range(2*r-1)]
    for p in range(2, r+1):
        M = sp.Matrix(p, p, lambda i, j: entries[i+j])
        det = (-1)**(p*(p-1)//2)*M.det(method="domain-ge")
        if m:
            terms = {a: poly(c) for a, c in sp.Poly(det, *symbols).terms() if c}
        else:
            terms = {(): poly(det)}
        if not terms:
            raise ArithmeticError("Identically zero determinant")
        yield p, terms


def simplex(terms, m, n):
    """Coefficients after homogenizing in u_0,...,u_m. No sampling."""
    den, lo, err = envelopes(n)
    zero = poly(0)
    d = max(map(sum, terms))
    result = {}
    for alpha, a in terms.items():
        linear = [den]*(d-sum(alpha))
        indices = [0]*len(linear)
        for j, times in enumerate(alpha):
            linear.extend([lo[j]]*times)
            indices.extend([j+1]*times)
        row = {(): a}
        for v, j in zip(linear, indices):
            out = {}
            for key, coeff in row.items():
                tmp = coeff*v
                for i in range(m+1):
                    k = tuple(sorted(key+(i,)))
                    out[k] = out.get(k, zero)+tmp+(coeff*err if j and i == j else zero)
            row = out
        for key, coeff in row.items():
            result[key] = result.get(key, zero)+coeff
    return tuple(result.values())


def nonnegative(q, A):
    if q.is_zero:
        return True
    if q.LC() < 0 or q.eval(A) < 0:
        return False
    if min(q.shift(A).all_coeffs()) >= 0:
        return True
    return ray(q, A)[0]


def witnesses(A, depth):
    yield A
    for j in range(depth+1):
        # The map i/(2^j-i) sends the dyadic grid to a dense set in (0,infty).
        for i in range(1, 2**j, 2):
            yield A + sp.Rational(i, 2**j-i)


def decide(terms, p, r, A, m, orders, depth):
    if len(terms) == 1 and not any(next(iter(terms))):
        ok = ray(next(iter(terms.values())), A)[int(p < r)]
        return ok, "polynomial"
    content = next(iter(terms.values())).monic()
    for c in terms.values():
        content = content.gcd(c).monic()
        if content.degree() == 0:
            break
    if p < r and not ray(content, A)[1]:
        return False, "forced interior zero"
    # Keeping the content in the polynomial also checks the correct signs across it.
    for n in orders:
        if n < m:
            continue
        tests = simplex(terms, m, n)
        for point in witnesses(A, depth):
            values = [q.eval(point) for q in tests]
            if max(values) <= 0 and min(values) < 0:
                return False, f"negative at s={point}, n={n}"
        if all(nonnegative(q, A) for q in tests):
            return True, f"n={n}, {len(tests)} coefficients, gcd degree {content.degree()}"
    return None, "unresolved"


def certify(A, r, lowest, coefficients, max_m=4, max_n=16, depth=2):
    if min(r, max_n) < 1 or max_m < 0 or depth < 0 or not coefficients:
        raise ValueError("Invalid bounds or empty input")
    A = sp.Rational(A)
    if A <= 0:
        raise ValueError("A must be positive")
    P = sp.expand(sum(sp.Rational(c)*s**(lowest+i) for i, c in enumerate(coefficients)))
    shift = max(0, -lowest)
    q = poly(P*s**shift)
    if q.eval(A) <= 0 or not ray(q, A)[1]:
        raise ValueError("Input must be positive on [A,infinity)")
    log, lower = [], 0
    for m in range(max_m+1):
        orders = sorted(set([max_n]+[2**i for i in range(max_n.bit_length())]))
        pending = False
        for p, terms in forms(P, r, m, shift):
            ok, reason = decide(terms, p, r, A, m, orders, depth)
            log.append((m, p, {True:"pass", False:"fail", None:"?"}[ok], reason))
            if ok is False:
                lower = m+1
                break
            if ok is None:
                pending = True
        else:
            if not pending:
                return (lower, m), log
    return (lower, None), log


def regression():
    for n, theta in product(range(1, 12), [0, sp.Rational(1, 3), sp.Rational(4, 5)]):
        den, nums, err = envelopes(n, sp.Rational(theta))
        assert den == poly(s*n*sp.laguerre(n, -s))
        assert all(min(p.all_coeffs()) >= 0 for p in nums)
        assert err == n
    print("33 mass and denominator checks passed")
    assert envelopes(2)[1] == (poly(s*(s+3)), poly(s))
    for d in range(4, 25):
        H = sum(sp.Rational(1, i) for i in range(1, d))
        Q = sum(sp.factorial(d-1)/sp.factorial(i)*s**i for i in range(d))
        U = sum(sp.factorial(d-1)/sp.factorial(i)*s**i*
                sum(sp.Rational(1, j) for j in range(i+1, d)) for i in range(d-1))
        assert min(poly(Q**2-(s**d+sp.factorial(d-1)/H)*U).all_coeffs()) >= 0
    print("21 coefficient tests for the two-term family")
    for d, r, value in [(4, 2, 2), (4, 3, 2), (4, 4, 2), (4, 5, 3),
                        (10, 3, 3), (10, 4, 3), (10, 5, 4)]:
        result, rows = certify("1/2", r, 0, [1]+[0]*(d-1)+[1], value, 4)
        assert result == (value, value), (result, rows)
        print("degree", d, "rank", r, "minimum", value, rows[-1])
    assert certify("1/8", 2, -2, [1, 2], 1, 8)[0] == (1, 1)
    assert certify("1/2", 2, 0, [1, 0, 0, 0, 1], 2, 1)[0] == (2, None)
    assert certify("1/2", 2, 0, [50000, 0, 0, 0, 0, 0, 1], 2, 8)[0] == (1, 2)
    assert certify("1/2", 2, 0, [50000, 0, 0, 0, 0, 0, 1], 2, 8, 6)[0] == (2, 2)
    p = 9+8*s+6*s**2+s**4+s**2*(s-1)**7*(s-9)/2**26
    for A in ["99/100", 1]:
        assert certify(A, 3, -1, list(reversed(poly(p).all_coeffs())), 1, 4)[0] == (1, 1)
    print("Laurent input, two incomplete bounds and both exact contacts passed")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--A", type=rational)
    cli.add_argument("--rank", type=int, default=2)
    cli.add_argument("--lowest", type=int, default=0)
    cli.add_argument("--coeff", nargs="+", type=rational)
    cli.add_argument("--max-m", type=int, default=4)
    cli.add_argument("--max-n", type=int, default=16)
    cli.add_argument("--depth", type=int, default=2)
    args = cli.parse_args()
    if args.A is None and args.coeff is None:
        regression()
    elif args.A is None or args.coeff is None:
        cli.error("Supply both --A and --coeff")
    else:
        (L, U), report = certify(args.A, args.rank, args.lowest, args.coeff,
                                args.max_m, args.max_n, args.depth)
        for row in report:
            print(*row)
        print(f"m={L}" if U == L else f"m>={L}" if U is None else f"{L}<=m<={U}")
