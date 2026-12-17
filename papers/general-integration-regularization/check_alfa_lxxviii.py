"""Exact algebra of blocks and divided differences, Alfa LXXVIII and LXXXIV."""
from fractions import Fraction as Q
from math import comb, factorial, prod
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")


def conv(p, q):
    out = [Q(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def recurrence():
    rng = Random(78)
    count = 0
    for size in range(1, 8):
        for degree in range(4):
            hs = [Q(i*i, 1000) for i in range(size)]
            polynomials = [[Q(rng.randrange(-7, 8), 3) for _ in range(degree)]+[Q(1)]
                           for h in hs]
            den = [Q(1)]
            for h in hs:
                for _ in range(degree+1):
                    den = conv(den, [1, h])
            n = len(den)-1
            jet = [sum(a*(-h)**(l-j)*(factorial(l)//factorial(l-j))
                       for h, poly in zip(hs, polynomials)
                       for j, a in enumerate(poly) if j <= l) for l in range(2*n+8)]
            assert any(jet[:n])
            assert not any(conv(den, jet)[n:len(jet)])
            count += len(jet)-n
    print("PASS", count, "exact recurrence coefficients")


def differences():
    for m in range(1, 25):
        step = Q(1, 10**4)
        for square in (False, True):
            hs = [step*(i*i if square else i) for i in range(m+1)]
            ws = [(-1)**m / prod(x-y for y in hs if y != x) for x in hs]
            T = sum(map(abs, ws))
            moments = [sum(w*(-x)**i for w, x in zip(ws, hs))/T/factorial(i)
                       for i in range(m+1)]
            assert moments == [0]*m+[1/(T*factorial(m))]
            if not square:
                assert moments[-1] == (step/2)**m
                assert [w/T for w in ws] == [Q((-1)**i*comb(m, i), 2**m) for i in range(m+1)]
    print("PASS 48 exact grids, through 24 consecutive cancellations")


if __name__ == "__main__":
    recurrence()
    differences()
