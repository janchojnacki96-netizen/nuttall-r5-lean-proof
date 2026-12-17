"""Exact open-ray sign test from Alfa CXCIV and applications CXCV.

Python 3, SymPy. Inputs are exact rational numbers.  No numerical root solver.
"""
from fractions import Fraction as Q
from functools import lru_cache

import sympy as sp

X, Z = sp.symbols("X Z")


def rational(value):
    v = sp.sympify(value)
    if not v.is_Rational:
        raise ValueError("use exact rational data")
    return Q(int(v.p), int(v.q))


@lru_cache(maxsize=16384)
def exp_bounds(s, m):
    """Lower and upper bounds on exp(-s), s nonnegative."""
    if s == 0:
        return Q(1), Q(1)
    assert s > 0 and m >= 0
    term = total = Q(1)
    for i in range(1, m + 1):
        term *= s / i
        total += term
    if s >= m + 2:
        return Q(0), 1 / total
    tail = (term * s / (m + 1)) / (1 - s / (m + 2))
    return 1 / (total + tail), 1 / total


def terms(poly):
    return [(i, j, rational(c)) for (i, j), c in poly.terms() if c]


def bounds(data, b, n, left, right, order):
    """Bound sum c*x^i*exp(-b*j*x^n) on a nonnegative interval."""
    assert 0 <= left <= right and b > 0
    lo = hi = Q(0)
    for i, j, c in data:
        low = left**i * exp_bounds(b*j*right**n, order)[0]
        high = right**i * exp_bounds(b*j*left**n, order)[1]
        if c < 0:
            low, high = high, low
        lo += c * low
        hi += c * high
    return lo, hi


def point_sign(data, b, n, x):
    # Only for a primitive irreducible exponential factor and x rational > 0.
    m = 8
    while True:
        lo, hi = bounds(data, b, n, x, x, m)
        if lo > 0 or hi < 0:
            return 1 if lo > 0 else -1
        m *= 2


def tail_start(data, b, n, a):
    d, lead = max((i, abs(c)) for i, j, c in data if j == 0)
    rest = sum((abs(c) for i, j, c in data if j == 0 and i < d), Q(0))
    other = sum((abs(c) for i, j, c in data if j), Q(0))
    degree = max(i for i, j, c in data)
    r = max(Q(1), a + 1)
    while True:
        if n*b*r**n >= degree:
            decay = exp_bounds(b*r**n, degree + 2)[1]
            if rest / r + other * r**degree * decay < lead:
                return r
        r *= 2


def positive_start(data, b, n):
    # At zero the exponential equals one. Differentiate until nonzero.
    expr = sum(c*X**i*Z**j for i, j, c in data)
    while expr.subs({X: 0, Z: 1}) == 0:
        expr = sp.expand(sp.diff(expr, X) - b*n*X**(n-1)*Z*sp.diff(expr, Z))
    deriv = terms(sp.Poly(expr, X, Z, domain=sp.QQ))
    eps = Q(1, 2)
    order = 8
    while True:
        low, high = bounds(deriv, b, n, Q(0), eps, order)
        if low > 0 or high < 0:
            return eps
        eps /= 2
        order += 4


def has_zero(factor, b, n, a):
    if factor.degree(Z) == 0:
        p = sp.Poly(factor.as_expr(), X, domain=sp.QQ)
        left = sp.Rational(a.numerator, a.denominator)
        return int(p.count_roots(left, sp.oo)) > int(p.eval(left) == 0)
    if factor.as_expr() == Z:
        return False
    # Change Z to exp(-abs(b)*x^n), factoring out the dominant exponential.
    data = terms(factor)
    j0 = max((j for i, j, c in data), key=lambda j: b*j)
    data = [(i, abs(j-j0), c) for i, j, c in data]
    b = abs(b)
    right = tail_start(data, b, n, a)
    left = a or positive_start(data, b, n)
    pending = [(left, right)]
    order = 8
    while pending:
        following = []
        for left, right in pending:
            low, high = bounds(data, b, n, left, right, order)
            if low > 0 or high < 0:
                continue
            if point_sign(data, b, n, left) != point_sign(data, b, n, right):
                return True
            mid = (left + right) / 2
            following.extend([(left, mid), (mid, right)])
        pending = following
        order += 4
    return False


def ray_sign(expr, b, n=1, a=0, strict=True):
    """Decide P(x,exp(b*x**n)) > 0 (or >= 0) for every x > a."""
    b, a = rational(b), rational(a)
    if not b or a < 0 or not isinstance(n, int) or n < 1:
        raise ValueError("nonzero b, positive integral n and nonnegative a required")
    if sp.sympify(expr).has(sp.Float):
        raise ValueError("inexact coefficient")
    poly = sp.Poly(expr, X, Z, domain=sp.QQ)
    if poly.is_zero:
        return not strict
    if max(terms(poly), key=lambda t: (b*t[1], t[0]))[2] < 0:
        return False
    for factor, power in poly.factor_list()[1]:
        if (strict or power % 2) and has_zero(factor, b, n, a):
            return False
    return True


def test_order(jets, r, b, n, a):
    """The jets share an omitted strictly positive factor."""
    for p in range(1, r + 1):
        hankel = sp.Matrix(p, p, lambda i, j: jets[i+j])
        det = (-1)**(p*(p-1)//2) * hankel.det(method="bareiss")
        num, den = sp.cancel(det).as_numer_denom()
        if not (den.is_positive or (sp.Poly(den, X, Z).is_monomial
                                    and den.subs({X: 1, Z: 1}) > 0)):
            raise ValueError("denominator must be a positive monomial")
        if num == 0:
            raise ValueError("identically zero determinant outside (67.1)")
        if not ray_sign(num, b, n, a, strict=p < r):
            return False
    return True


def single_weight(poly, r, k, b, c, weight):
    """Y=exp(b*x^u), t=x^v. Function exp(c*x^u-weight*Y)*poly(x,Y)."""
    k, b, c, weight = map(rational, (k, b, c, weight))
    if min(k, b, weight) <= 0 or r < 1:
        raise ValueError("positive k, b, weight and order required")
    u, v = k.numerator, k.denominator
    jets = [sp.sympify(poly)]
    for _ in range(2*r - 2):
        f = jets[-1]
        dx = sp.diff(f, X) + u*X**(u-1)*(b*Z*sp.diff(f, Z)+(c-weight*b*Z)*f)
        jets.append(sp.expand(dx / (v*X**(v-1))))
    return test_order(jets, r, b, u, Q(0))


def many_weights(poly, r, step, b=1, c=0):
    """k=1, X=exp(b*t), Z=exp(-step*X), function exp(c*t)*poly(X,Z)."""
    step, b, c = map(rational, (step, b, c))
    if min(step, b) <= 0 or r < 1:
        raise ValueError("positive step, b and order required")
    jets = [sp.sympify(poly)]
    for _ in range(2*r - 2):
        f = jets[-1]
        jets.append(sp.expand(c*f+b*X*(sp.diff(f, X)-step*Z*sp.diff(f, Z))))
    return test_order(jets, r, -step, 1, Q(1))


def primitive(poly, k, b, c, weight):
    """Polynomial primitive or None when this representation is unavailable."""
    k, b, c, weight = map(rational, (k, b, c, weight))
    if min(k, b, weight) <= 0:
        raise ValueError("positive k, b and weight required")
    u, v = k.numerator, k.denominator
    h = u * X**(u-1)
    rem = sp.expand(-v*X**(v-1)*poly)
    result = sp.Integer(0)
    while rem != 0:
        p = sp.Poly(rem, Z)
        j = p.degree()
        if j < 1:
            return None
        coeff = sp.cancel(-p.LC() / (weight*b*h))
        if not coeff.is_polynomial(X):
            return None
        term = coeff*Z**(j-1)
        result += term
        rem = sp.expand(rem-sp.diff(term, X)
                        -h*(b*Z*sp.diff(term, Z)+(c-weight*b*Z)*term))
    return sp.expand(result)


if __name__ == "__main__":
    assert ray_sign(0, -1, strict=False) and not ray_sign(0, -1)
    assert ray_sign((X-1)**3*Z, -1, a=1)
    assert not ray_sign((X-1)**3*Z, -1)
    assert ray_sign((Z-Q(1,4))**2*(X-2)**4, -1, strict=False)
    assert not ray_sign((Z-Q(1,4))**2, -1)
    assert not ray_sign((3*Z-1)*(4*Z-1), -1)
    assert ray_sign(Z-1-X**3, 1, n=3)
    assert not ray_sign(Z-1-2*X**3, 1, n=3)
    assert ray_sign((4*Z-1)**2, -1, a=2)
    assert ray_sign(1+X**2-Z, -1, n=2)
    assert not ray_sign(X*Z-3, 1, n=2)
    assert ray_sign((X**2-2)**2, -1, strict=False)
    assert not ray_sign((X**2-2)**2, -1)
    assert many_weights(Z+Z**2, 2, 1)
    assert not many_weights(Z+1000*Z**2, 2, 1)
    assert not single_weight(1, 2, Q(1,3), 1, 0, 1)
    assert single_weight(1, 2, Q(1,3), 1, 3, 1)
    assert single_weight(1, 4, 1, 1, 0, 1)
    for a in (Q(1,5), Q(1,4), Q(1,3)):
        f = Z*(Z+1)
        g = primitive(f, 1, 1, 0, a)
        assert sp.expand(g-(Z+1)/a-1/a**2) == 0
        assert single_weight(f, 2, 1, 1, 0, a) == (a >= Q(1,4))
        assert single_weight(g, 2, 1, 1, 0, a)
        assert primitive(g, 1, 1, 0, a) is None
    print("CXCIV-CXCV: exact open-ray signs, multiplicities and SR tests passed")
