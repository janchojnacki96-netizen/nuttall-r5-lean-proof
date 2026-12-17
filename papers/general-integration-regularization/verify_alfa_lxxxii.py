"""Exact rational enclosures for scalar constants in (82.5) and (83.1).
Standard library only. Does not verify the contour reductions.
"""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O")

S = 10**46


class I:
    # bounds are integer multiples of 1/S
    def __init__(self, lo, hi):
        assert lo <= hi
        self.l, self.u = lo, hi

    def __neg__(self):
        return I(-self.u, -self.l)

    def __add__(self, y):
        y = num(y)
        return I(self.l+y.l, self.u+y.u)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-num(y))

    def __rsub__(self, y):
        return num(y) + (-self)

    def __mul__(self, y):
        y = num(y)
        p = [a*b for a in (self.l, self.u) for b in (y.l, y.u)]
        return I(min(p)//S, -(-max(p)//S))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = num(y)
        assert y.l > 0
        return self * I(S*S//y.u, -(-S*S//y.l))

    def __rtruediv__(self, y):
        return num(y)/self

    def __pow__(self, p):
        assert isinstance(p, int) and p >= 0
        r = num(1)
        for _ in range(p):
            r = r*self
        return r

    def root(self, p):
        assert self.l >= 0 and p >= 2
        def lower(x):
            if p == 2:
                return isqrt(x*S)
            a, b = 0, max(S, x)+1
            while b-a > 1:
                m = (a+b)//2
                if m**p <= x*S**(p-1):
                    a = m
                else:
                    b = m
            return a
        return I(lower(self.l), lower(self.u)+1)

    def inside(self, lo, hi):
        return num(lo).u < self.l and self.u < num(hi).l


def num(x):
    if isinstance(x, I):
        return x
    assert isinstance(x, (int, str, F))
    t = F(x)*S
    return I(t.numerator//t.denominator, -(-t.numerator//t.denominator))


def series(x, alternating):
    # atan or atanh on [-1/2,1/2]. Tail <= 2*(1/2)^201 < 1/S.
    assert 2*max(abs(x.l), abs(x.u)) <= S
    xx = -(x*x) if alternating else x*x
    val = num(0)
    for n in reversed(range(100)):
        val = 1/num(2*n+1)+xx*val
    return x*val+I(-1, 1)


P = 8*series(num("1/5"), True)-2*series(num("1/239"), True)
log2 = 2*series(num("1/3"), False)


def log(x):
    assert x.l > 0
    j = 0
    while 2*x.l < S:
        x = 2*x
        j += 1
    return 2*series((x-1)/(x+1), False)-j*log2


def data(s, n=1, m=4):
    # k=n/m, Z=(1-s)^(m/n)
    t = 1-num(s)
    if n > 1:
        t = t.root(n)
    Z, Zd, k = t**m, t**(m-n), num(n)/m
    y = 1-Z
    x = (Z/(2-Z)).root(2)
    alpha = 2*series(x, True) if 2*x.u <= S else P-2*series((1-x)/(1+x), True)
    v = -log(x)
    l = 1/(Z*(2-Z)).root(2)
    H, J = l*alpha, l*P*Zd
    N = H-J
    dN = H*y-1-J*(k*y-(1-k))
    return N/v, v*dN-N


def bracket(a, b):
    return I(num(a).l, num(b).u)


def run():
    assert P.inside("1.57079632679489661", "1.57079632679489662")
    a, b = "0.43816429475260", "0.43816429475263"
    assert data(a)[1].l > 0 and data(b)[1].u < 0
    top = bracket(a, b)
    assert (8*data(top)[0]).inside("2.14042129", "2.14042130")
    assert (1/top).inside("2.28224894", "2.28224895")
    c, d = "0.29253999039590", "0.29253999039593"
    assert num(d).u < top.l and 2*num(c).l > top.u and 2*num(d).u < S
    def gap(z):
        return data(z)[0]-data(2*num(z))[0]
    assert gap(c).u < 0 and gap(d).l > 0
    assert (8*data(bracket(c, d))[0]).inside("2.08033665", "2.08033666")
    assert data("1/3")[0].inside("0.26370551", "0.26370552")
    assert data("1/5")[0].inside("0.24658872", "0.24658873")
    assert data("1/2", 9, 20)[0].u < 0
    assert data("1/2", 9, 20)[1].l > 0
    za, zb = "0.1562287720083", "0.1562287720084"
    assert data(za, 2, 5)[0].u < 0 and data(zb, 2, 5)[0].l > 0
    assert (1/bracket(za, zb)).inside("6.40086961", "6.40086962")
    ma, mb = "0.9213972134106", "0.9213972134107"
    assert data(ma, 2, 5)[1].l > 0 and data(mb, 2, 5)[1].u < 0
    assert (1/bracket(ma, mb)).inside("1.08530825", "1.08530826")
    print("PASS scalar enclosures in (82.5), k=9/20 and both thresholds for k=2/5")


if __name__ == "__main__":
    run()
