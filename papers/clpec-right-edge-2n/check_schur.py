#!/usr/bin/env python3
"""Small, exact checks for Klin_Schura.md. No zeros or theta samples required."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import prod

counts = Counter()


def check(name, statement):
    if not statement:
        raise AssertionError(name)
    counts[name] += 1


def trim(lam):
    return tuple(a for a in lam if a)


def in_box(width, height):
    for seq in combinations_with_replacement(range(width+1), height):
        yield trim(seq[::-1])


@lru_cache(None)
def weights(lam, m):
    """Expand a Schur polynomial by successively removing horizontal strips."""
    if len(lam) > m:
        return Counter()
    if not m:
        return Counter({(): 1})
    limits = [range(b, a+1) for a, b in zip(lam, lam[1:]+(0,))]
    out = Counter()
    for prev in product(*limits):
        k = sum(lam)-sum(prev)
        for word, c in weights(trim(prev), m-1).items():
            out[word+(k,)] += c
    return out


def evaluate(lam, w):
    for a, c in weights(lam, len(w)).items():
        yield a, c*prod(x**k for x, k in zip(w, a))


def schur(lam, w):
    return sum(c for a, c in evaluate(lam, w))


def test_means():
    for w in [(13, 9, 3, 1), (1, 2, 4, 9, 20)]:
        m = len(w)
        for lam in in_box(4, m):
            if not lam:
                continue
            R, P = lam[0], len(lam)
            terms = list(evaluate(lam, w))
            total = sum(c for a, c in terms)
            means = [Q(sum(c*a[i] for a, c in terms), total) for i in range(m)]
            for i, j in combinations(range(m), 2):
                check("covariance", sum(a[i]*a[j]*c for a, c in terms)
                      <= means[i]*means[j]*total)
            for i in range(m):
                lhs = sum(w[j]*(means[i]-means[j])/(w[i]-w[j])
                          for j in range(m) if i != j)
                tight = Q(sum((R-a[i])*(P+a[i])*c for a, c in terms), total)
                check("trace", 0 <= lhs <= tight <= (R-means[i])*(P+means[i]))
                if lam[-1] == R:
                    check("rectangle", lhs == tight)
            for row in range(P):
                if row+1 < P and lam[row] == lam[row+1]:
                    continue
                prev = trim(lam[:row]+(lam[row]-1,)+lam[row+1:])
                smaller = list(evaluate(prev, w))
                small_total = sum(c for a, c in smaller)
                for k, i in product(range(1, R+1), range(m)):
                    check("dominance", sum(c for a, c in terms if a[i] >= k)*small_total
                          >= sum(c for a, c in smaller if a[i] >= k)*total)


def test_pair():
    for lam in in_box(5, 4):
        hist = Counter()
        for a, c in evaluate(lam, (2, 2, 3, 1)):
            hist[a[0]-a[1]] += c
        R = max(lam, default=0)
        mult = {d: hist[d]-hist[d+2] for d in range(R+1)}
        check("pair weights", min(mult.values()) >= 0)
        check("pair moment", 3*sum(c*k*k for k, c in hist.items())
              == sum(c*(d+1)*d*(d+2) for d, c in mult.items()))
    # Exact sine quotient via the polynomial recurrence for 3+4i and 3-4i.
    for d in range(25):
        a, b = 1, 6
        for _ in range(d):
            a, b = b, 6*b-25*a
        # Sum of real parts of (3+4i)^k (3-4i)^(d-k), by integer arithmetic.
        re = im = 0
        for k in range(d+1):
            x, y = 1, 0
            for j in range(d):
                t = 4 if j < k else -4
                x, y = 3*x-t*y, t*x+3*y
            re, im = re+x, im+y
        check("pair phase", (re, im) == (a, 0))


def test_complements():
    for p, ell, r in product(range(1, 4), range(1, 4), range(1, 5)):
        X, Y = (11, 9, 8)[:ell], (7, 5, 3, 2, 1)
        rhs = sum(schur(nu, tuple(Q(1, a) for a in X))*schur((r,)*p+nu, Y)
                  for nu in in_box(r, ell))
        # Dual Jacobi-Trudi on the left, independent of the branching code.
        def e(k):
            return sum(prod(t) for t in combinations(X+Y, k)) if k >= 0 else 0
        from check_edge_identities import det
        lhs = det([[e(p+ell+j-i) for j in range(r)] for i in range(r)])
        check("split", lhs == prod(X)**r*rhs)


def test_rsk():
    # 2 by 2 matrix. LPP <= r is a + max(b,c) + d <= r.
    for r in range(1, 7):
        X, Y = (8, 6), (3, 1)
        law = Counter()
        for a, b, c, d in product(range(r+1), repeat=4):
            if a+max(b, c)+d <= r:
                law[a+b, c+d] += (Q(Y[0], X[0])**a*Q(Y[1], X[0])**b
                                  * Q(Y[0], X[1])**c*Q(Y[1], X[1])**d)
        theory = Counter()
        for w, c in evaluate((r, r), X+Y):
            theory[r-w[0], r-w[1]] += Q(c, prod(X)**r)
        check("conditioned RSK", theory == law)


@lru_cache(None)
def vertical(lam, size, height):
    """All possible additions of a vertical strip, with a height cap."""
    z = lam+(0,)*(height-len(lam))
    out = []
    for I in combinations(range(min(len(lam)+size, height)), size):
        v = list(z)
        for i in I:
            v[i] += 1
        if all(a >= b for a, b in zip(v, v[1:])):
            out.append(trim(v))
    return out


def paths(lam, sizes, height):
    ways = Counter({lam: 1})
    for k in sizes:
        step = Counter()
        for now, c in ways.items():
            for new in vertical(now, k, height):
                step[new] += c
        ways = step
    return ways


def test_pieri():
    # Track multiplicities as integers, before evaluating final Schur functions.
    for J, K in [(1, 1), (2, 1), (2, 2), (3, 1)]:
        B, r, p = 2*J, 3*J+1, 4
        cap = p+J+B*K
        for nu in in_box(J, J):
            d = sum(nu)
            if not 1 <= d <= J:
                continue
            full = paths((r,)*p+nu, (K,)*B, cap)
            target = paths((r,)*p, (K+1,)*d+(K,)*(B-d), cap)
            factored, first_zero = Counter(), Counter()
            for b in product(range(K+1), repeat=B):
                top = paths((), [K-i for i in b], p)
                bottom = paths(nu, b, cap-p)
                for alpha, n in top.items():
                    upper = tuple(r+x for x in alpha)+(r,)*(p-len(alpha))
                    for eta, m in bottom.items():
                        factored[upper+eta] += n*m
                        if not any(b[:d]):
                            first_zero[upper+eta] += n*m
            check("Pieri split", factored == full)
            for lam, c in full.items():
                u = sum(lam[p:])-d
                check("Pieri cap", lam[0] <= r+B and len(lam) <= cap)
                if d+u <= J:
                    check("Pieri permutation", c <= 2**d*first_zero[lam])
                    check("Pieri injection", first_zero[lam] <= target[lam])


if __name__ == "__main__":
    test_means()
    test_pair()
    test_complements()
    test_rsk()
    test_pieri()
    print(dict(counts))
    print("PASS", sum(counts.values()))
