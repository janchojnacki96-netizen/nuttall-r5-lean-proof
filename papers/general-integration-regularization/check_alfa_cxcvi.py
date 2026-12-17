"""Bare polynomial identities and rational certificates for Alfa CXCVI-CXCVIII.

Run without -O. No floating-point arithmetic is used in the certificates.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial
import sympy as sp


def identities():
    # b = g_{m+1}. Entries of A are jets of -b'.
    for p in range(1, 6):
        y = sp.symbols("y:" + str(2*p))
        def det(k, shift, deriv=False):
            if k == 0:
                return sp.Integer(not deriv)
            mat = sp.Matrix(k, k, lambda i, j: y[i+j+shift+int(deriv and j == k-1)])
            return (-1)**(k*(k-1)//2+k*shift)*mat.det(method="berkowitz")
        eq = det(p, 0, True)*det(p-1, 1)-det(p, 0)*det(p-1, 1, True)
        assert sp.expand(eq+det(p, 1)*det(p-1, 0)) == 0
    s, x = sp.symbols("s x")
    jet = [x+s]
    for j in range(8):
        jet.append(sp.expand(s*(sp.diff(jet[-1], s)-jet[-1])))
    for p in range(1, 6):
        mat = sp.Matrix(p, p, lambda i, j: jet[i+j])
        charlier = sum(comb(p, j)*sp.ff(x, j)*s**(p-j) for j in range(p+1))
        expected = (-s)**(p*(p-1)//2)*charlier
        for j in range(p):
            expected *= factorial(j)
        assert sp.expand(mat.det(method="bareiss")-expected) == 0


def neg_exp(t, bits):
    """Bounds on exp(-t), t >= 0. Taylor sum at positive t, then invert."""
    t = Q(t)
    assert t >= 0
    term = total = Q(1)
    j = 0
    while j+2 <= 2*t or 2*term*(1 << bits) > total:
        j += 1
        term *= t/j
        total += term
    return 1/(total+2*term), 1/total


def floor_at(x, scale):
    return x.numerator*scale//x.denominator


def ceil_at(x, scale):
    return -floor_at(-x, scale)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def mul(a, b):
    prods = [s*t for s in a for t in b]
    return min(prods), max(prods)


def times(c, a):
    return (c*a[0], c*a[1]) if c >= 0 else (c*a[1], c*a[0])


def moments(r, a, M, precision):
    """Enclose g_1(0),...,g_M(0) by the two endpoint series in (198.1)."""
    N, x = r, Q(2*r-3, 2)
    B = 1
    bits = 16*precision+256
    scale = 1 << bits
    while True:
        eb = neg_exp(B, bits)
        low, high = a/eb[1], a/eb[0]
        if low >= 2*precision:
            break
        B += 1
    # Tail integral bounded by (x+2)*2^-precision/N^m.
    U = ceil_at(high, 1)
    if U > bits//2:
        raise ValueError('increase precision for large input weight')
    z = (floor_at(low, scale), ceil_at(high, scale))
    ebN = (floor_at(eb[0]**N, scale), ceil_at(eb[1]**N, scale))
    # V0, VB enclose a^l/l!, exp(-N*B)*(a*exp(B))^l/l! at scale.
    V0, VB = (scale, scale), ebN
    totals = [[0, 0] for _ in range(M)]
    L = 0
    while True:
        d = L-N
        if d == 0:
            power = Q(1)
            for k in range(M):
                power *= Q(B, k+1)
                lo, hi = times((-1)**L*(x-L)*power, V0)
                totals[k][0] += floor_at(lo, 1)
                totals[k][1] += ceil_at(hi, 1)
        else:
            # E_k = exp(d*B)*p_k+q_k, E_k = integral exp(d*w)*w^k/k!
            coef, const, power = Q(1, d), -Q(1, d), Q(1)
            for k in range(M):
                term = times((-1)**L*(x-L), add(times(coef, VB), times(const, V0)))
                totals[k][0] += floor_at(term[0], 1)
                totals[k][1] += ceil_at(term[1], 1)
                power *= Q(B, k+1)
                coef, const = (power-coef)/d, -const/d
        if L >= 4*U and (x+L+1)*U**(L+1)*(1 << precision) <= factorial(L+1):
            break
        L += 1
        V0 = (V0[0]*a.numerator//(a.denominator*L),
              -((-V0[1]*a.numerator)//(a.denominator*L)))
        VB = (VB[0]*z[0]//(scale*L), -((-VB[1]*z[1])//(scale*L)))
    out = {}
    for k, (lo, hi) in enumerate(totals):
        unit = Q(1, (1 << precision)*N**(k+1))
        out[k+1] = (Q(lo, scale)-unit, Q(hi, scale)+(x+3)*unit)
    return out


def determinant(mat):
    p = len(mat)
    total = (Q(0), Q(0))
    for perm in permutations(range(p)):
        inversions = sum(perm[i] > perm[j] for i in range(p) for j in range(i+1, p))
        sign = (-1)**(p*(p-1)//2+inversions)
        term = (Q(sign), Q(sign))
        for i, j in enumerate(perm):
            term = mul(term, mat[i][j])
        total = add(total, term)
    return total


def certify(r, a, M, precision=120):
    assert isinstance(a, Q) and a > 0 and M >= 0 and r >= 2
    vals = moments(r, a, M, precision) if M else {}
    s = sp.Symbol("s")
    p = s+sp.Rational(2*r-3, 2)
    expa = neg_exp(a, precision+32)
    for k in range(2*r-1):
        vals[-k] = times((-1)**k*Q(p.subs(s, a)), expa)
        p = sp.expand(s*sp.diff(p, s)-(s+r)*p)
    def T(m):
        return determinant([[vals[m-i-j] for j in range(r)] for i in range(r)])
    # Multiplication by (-1)^i, (-1)^j in the two indices cancels.
    return T(M-1) if M else None, T(M)


def binade(q):
    assert q > 0
    k = q.numerator.bit_length()-q.denominator.bit_length()
    if q < Q(2)**k:
        k -= 1
    assert Q(2)**k <= q < Q(2)**(k+1)
    return k


if __name__ == "__main__":
    identities()
    print("CXCVI-CXCVII: 10 symbolic identities verified")
    for r, a, M in [(2, Q(1,4), 0), (2, Q(1,8), 1), (2, Q(1,64), 4),
                    (2, Q(1,5000), 10), (3, Q(1,9), 1),
                    (3, Q(1,300), 5), (3, Q(1,10000), 10),
                    (2, Q(1,5000000), 20), (4, Q(1,400), 5),
                    (5, Q(1,500), 5), (4, Q(1,15000), 10)]:
        before, now = certify(r, a, M, precision=180 if r >= 4 or M > 10 else 120)
        assert now[0] > 0 and (not M or before[1] < 0)
        print(r, a, M, binade(-before[1]) if M else "-", binade(now[0]))
