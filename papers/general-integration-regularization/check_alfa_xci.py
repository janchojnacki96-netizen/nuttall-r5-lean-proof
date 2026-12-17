"""Exact finite checks of the derivative projection in Alfa XCI. Standard library."""
from fractions import Fraction as F
from math import comb, factorial
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")


def diff(v, h):
    return [b+h*a for a, b in zip(v, v[1:])]


def act(v, nodes):
    for h in nodes:
        v = diff(v, h)
    return v


def project(v, keep, drop):
    # Recover the first len(keep) derivatives with no division inside keep.
    v = act(v, drop)
    jet = []
    for h in keep:
        jet.append(v[0])
        v = diff(v, h)
    for h in reversed(drop):
        tail = 0
        for i in reversed(range(len(keep))):
            tail = (jet[i]-tail)/(h-keep[i])
            jet[i] = tail
    out = []
    for _ in keep:
        out.append(jet[0])
        jet = [b-h*a for a, b, h in zip(jet, jet[1:], keep)]
    return out


def moments(parts, n):
    # Taylor data of sum p(z) exp(-h z) at z=0.
    return [sum(c*comb(i, j)*factorial(j)*(-h)**(i-j)
                for h, poly in parts for j, c in enumerate(poly) if j <= i)
            for i in range(n)]


def nodes(parts):
    return [h for h, poly in parts for _ in poly]


def run():
    rng = Random(197)
    count = 0
    for power in (6, 18, 60, 120):
        for size in range(2, 8):
            for d in range(3):
                pts = [(F(i // 2, 13) + F(i % 2, 10**power),
                        [rng.randint(-8, 8) for _ in range(d+1)]) for i in range(size)]
                n = len(nodes(pts))
                v = moments(pts, n+2)
                assert act(v, nodes(pts)) == [0, 0]
                for cut in range(1, size):
                    subset, rest = pts[:cut], pts[cut:]
                    k = nodes(subset)
                    assert project(v[:n], k, nodes(rest)) == moments(subset, len(k))
                    count += 1
    print("PASS", count, "exact projections including repeated nodes and gaps down to 1e-120")
    for d in range(1, 21):
        h = F(1, 10**25)
        v = moments([(j*h, [(-1)**j*comb(d, j)]) for j in range(d+1)], d+1)
        assert v[:-1] == [0]*d and v[-1] == factorial(d)*h**d
    print("PASS 20 orders of exact moment cancellation")


if __name__ == "__main__":
    run()
