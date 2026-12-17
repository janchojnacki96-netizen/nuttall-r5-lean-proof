"""Internal checks for LI, not a verification of uniform error bounds."""
from fractions import Fraction as Q
from itertools import permutations
from math import gamma, log, log1p, prod


def det(a):
    if not a:
        return 1
    return sum((-1)**i * x * det([row[:i]+row[i+1:] for row in a[1:]])
               for i, x in enumerate(a[0]))


def rising(b, h):
    return prod(b+i for i in range(h))


def sign(x):
    assert x
    return 1 if x > 0 else -1


def check_parity():
    count = 0
    for s in range(1, 5):
        for ns in permutations(range(4), s):
            for xi in (Q(1, 10), Q(-1, 10)):
                beta = -ns[-1]+xi
                bs = [-n for n in ns[:-1]] + [beta]
                mat = [[rising(b, i) for i in range(s)] for b in bs]
                base = det(mat)
                cofactor = det([row[:-1] for row in mat[:-1]])
                gap = prod(beta-b for b in bs[:-1])
                assert cofactor/base == 1/gap
                # Check Gamma's sign via the recurrence up to 1+xi.
                g = sign(rising(beta, ns[-1]+1))
                assert g == sign(gamma(float(beta)))
                for c in (1, -ns[-1]):
                    v = beta-c
                    for m in range(4):
                        wanted = sign(v**m)*g*sign(gap)
                        for r in (100, 101):
                            star = r if (-1)**r*wanted == -1 else r-1
                            # Add only the last-column correction to L_0.
                            hits = []
                            for j in (r-1, r):
                                changed = [row[:] for row in mat]
                                changed[-1][-1] += (-1)**j*g*v**m
                                if det(changed)/base < 1:
                                    hits.append(j)
                            assert hits == [star]
                            count += 1
    return count


def root(t, log_v, log_xi_per_r):
    # t = log r, u = m/r, a = 1. No need to form r or xi itself.
    def score(u):
        z = t + log1p(-u)
        return (1-u)*(z-1)+u*(log_v-z)+log_xi_per_r

    if score(0) <= 0:
        return 0
    lo, hi = 0., 0.55
    assert score(hi) < 0
    for _ in range(60):
        mid = (lo+hi)/2
        if score(mid) > 0:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def check_limits():
    count = 0
    for rate in (0.1, 0.4, 0.6, 1., 1.2, 2.5):
        for t in (20., 200., 2000., 20000.):
            # For |v| bounded away from zero use its limiting value 1.
            u = root(t, 0., -rate*t)
            assert abs(u-max(0., (1-rate)/2)) < 1/t
            # Polynomial approach with v = xi, ignoring log(xi)/r below.
            u = root(t, -rate*t, 0.)
            assert abs(u-1/(2+rate)) < 1/t
            count += 2
    # Fixed m, v = xi = r^(-sigma*r), s=1, c=N=0. Here xi>0.
    # Check both endpoints of the coefficient bound -1/2 <= 2xi-1/2 <= 0.
    for rate, cost in ((0.15, 6), (0.4, 2), (0.6, 1), (1.2, 0)):
        for r in (10**8, 10**8+1, 10**12, 10**12+1):
            j = r if r % 2 else r-1
            for m in range(cost+1):
                d = j-m
                log_xi = -rate*r*log(r)
                main = d*(log(d)-1)+(m+1)*log_xi-m*log(d)
                for coeff in (-0.5, 0.):
                    score = (main+coeff*log(r))/(r*log(r))
                    assert sign(score) == (1 if m < cost else -1)
                    assert abs(score-(1-(m+1)*rate)) < 2/log(r)
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(check_parity(), "exact cofactor and parity comparisons")
    print(check_limits(), "scalar threshold checks")
    print("PASS. No claim about uniform error bounds or onset orders.")
