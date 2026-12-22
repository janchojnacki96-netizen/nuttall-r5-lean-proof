#!/usr/bin/env python3
"""Exact algebra checks only; these are not theta sign certificates."""
from fractions import Fraction
from functools import lru_cache
from random import Random


def det(a):
    a = [row[:] for row in a]
    n = len(a)
    prev, sign = 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        p = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                v = a[i][j] * p - a[i][k] * a[k][j]
                a[i][j], rem = divmod(v, prev)
                assert rem == 0
            a[i][k] = 0
        prev = p
    return sign * a[-1][-1]


def check():
    rng = Random(20261222)
    counts = dict(standard=0, top=0, even=0, odd=0, telescopes=0, skipped=0)
    for trial in range(4):
        b = {i: rng.randint(-50, 50) for i in range(-64, 97)}
        b[0] = 53
        # Include the parity rule for negative even indices in half the trials.
        if trial % 2:
            for i in range(-64, 0, 2):
                b[i] = 0

        @lru_cache(None)
        def B(R, d, t2):
            assert 0 <= d < R
            return det([[b[2*j+t2-(d+i if i<d else 2*i)]
                         for j in range(R)] for i in range(R)])

        def X(R, n, d):
            return B(R, d, 2*(n+d//2))

        for r in range(2, 11):
            for n in range(1, 5):
                for d in range(r-1):
                    for s in range(d//2+1):
                        t2=2*(n+s)
                        if r == d+2:
                            den=B(r-1,d,t2-1)
                            high=B(r,d+1,t2+1)
                            counts['top']+=1
                        else:
                            den=B(r-1,d+1,t2)
                            high=B(r,d+2,t2+2)
                            counts['standard']+=1
                        assert B(r,d,t2)*den == (
                            high*B(r-1,max(d-1,0),t2-2)
                            +B(r,d+1,t2)*B(r-1,d,t2))
                for d in range(r-2):
                    if d % 2 == 0:
                        prev = X(r-1,n,d-1) if d else X(r-1,n-1,0)
                        assert X(r,n,d)*X(r-1,n,d+1) == (
                            X(r,n,d+2)*prev + X(r,n,d+1)*X(r-1,n,d))
                        counts['even']+=1
                    else:
                        assert X(r,n,d)*X(r-1,n-1,d+1) == (
                            X(r,n,d+2)*X(r-1,n-1,d-1)
                            +X(r,n-1,d+1)*X(r-1,n,d))
                        counts['odd']+=1
                for a in range(1,(r-2)//2+1):
                    A=lambda k:X(r,n,2*k)
                    C=lambda k:X(r,n,2*k+1)
                    P=lambda k:X(r,n-1,2*k)
                    aa=lambda k:X(r-1,n,2*k)
                    cc=lambda k:X(r-1,n,2*k+1) if k>=0 else X(r-1,n-1,0)
                    pp=lambda k:X(r-1,n-1,2*k)
                    if any(pp(k)==0 for k in range(a+1)) or any(cc(k)==0 for k in range(-1,a)):
                        counts['skipped']+=1
                        continue
                    for k in range(a):
                        assert Fraction(C(k),pp(k)) == Fraction(C(a),pp(a))+sum(
                            Fraction(P(j+1)*cc(j),pp(j)*pp(j+1)) for j in range(k,a))
                        assert Fraction(A(k),cc(k-1)) == Fraction(A(a),cc(a-1))+sum(
                            Fraction(C(j)*aa(j),cc(j-1)*cc(j)) for j in range(k,a))
                        counts['telescopes']+=2
    print(counts)


if __name__ == '__main__':
    check()
