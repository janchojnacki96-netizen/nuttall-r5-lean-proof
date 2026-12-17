"""Exact polynomial and rational checks for Alfa CCIX–CCX. Run without -O."""
from fractions import Fraction as Q
from math import factorial
import sympy as sp


def log_bounds(x, n=100):
    """Bounds for log(x) via repeated halving and the atanh series."""
    def small(y):
        z = (y-1)/(y+1)
        assert 0 <= z <= Q(1, 3)
        v = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
        return v, v + 2*z**(2*n+1)/((2*n+1)*(1-z*z))
    b = 0
    while x > 2:
        x /= 2
        b += 1
    return tuple(l + b*d for l, d in zip(small(x), small(Q(2))))


def r_bounds(a, cut=160, n=660):
    """Bound exp(a) E1(a) using Taylor on [0,cut] with a rigorous tail."""
    lo, hi = log_bounds(Q(a+cut, a))
    # I_j = A_j + B_j log((a+cut)/a). Sum coefficients separately.
    A, B, total, factor, weight = Q(0), 1, Q(0), Q(1), Q(1)
    for j in range(1, n+1):
        A, B = Q(cut**j, j)-a*A, -a*B
        weight /= -j
        total += A*weight
        factor += B*weight
    assert factor > 0
    err = Q(cut**(n+2), a*factorial(n+2))
    tail = Q(2, 5)**cut/a  # exp(1) > 5/2
    return total+factor*lo-err, total+factor*hi+err+tail


def algebra():
    u, a, c, d = sp.symbols("u a c d", positive=True)
    def sign_poly(P):
        return P**2 - P*(P.diff(u)+(a+u)*P.diff(u, 2)) + (a+u)*P.diff(u)**2
    q1 = 1-2*a*c-4*c*u+(2*c+2*a*c**2)*u**2+c**2*u**4
    q2 = (d**2*u**6+d*u**5/a+(3*a*d**2-d/(2*a)+1/(4*a**2))*u**4
          +4*d*u**3+(3/(2*a)-9*d)*u**2-(6*a*d+2/a)*u)
    assert sp.expand(sign_poly(1+c*u**2)-q1) == 0
    assert sp.expand(sign_poly(1+u**2/(2*a)+d*u**3)-q2) == 0
    R = sp.Symbol('R')
    def avg(P):
        H, rem = sp.div(P, u+a, u)
        return sp.expand(sum(coef*sp.factorial(j) for (j,), coef in
                             sp.Poly(H,u).terms()) + R*rem)
    B = 1-a+a*a*R
    C = 2-a+a*a-a**3*R
    assert avg(u**2) == B and avg(u**3) == C
    assert sp.expand(avg(u*(u-2)**2)-(a+2)*(a+1-a*(a+2)*R)) == 0
    assert sp.expand(C-(a+1-a*(a+2)*R) - ((a-1)**2+a*(a+1)*(2-a)*R)) == 0
    # In CCIX the h^(2q) term outranks every other permutation.
    for q in range(1, 9):
        for alpha in (Q(1, 20), Q(1, 2), Q(19, 20)):
            lam = 2*q-2+alpha
            assert min(0, lam-2*q+2) == 0
            assert 2*(lam-2*q+1) > lam-2*q
            assert sp.ff(sp.Rational(lam.numerator, lam.denominator), 2*q) < 0
            assert sp.ff(sp.Rational(lam.numerator, lam.denominator)+1, 2*q) > 0


def thresholds():
    # Bound for T_22 at threshold, uniform up to s=6 (CCX section 3).
    lower = Q(1, 3**52 * 8*81*10*100**4 *7*9)
    assert lower > Q(1,10**40) > 4*100**2*Q(1,10**46)
    for a, raw in [(1, '67687502817870086844136127504172485846471200668367'),
                   (2, '02464708796615496391285787466330259645608460311871')]:
        low, high = r_bounds(a)
        assert 0 < high-low < Q(1, 10**55)
        def threshold(R):
            if a == 1:
                return 1/R-1
            assert 4-8*R > 0
            return (Q(3,4)-2*R)/(4-8*R)
        left = Q(int(raw), 10**len(raw))
        right = left+Q(1, 10**len(raw))
        assert right-left <= Q(1, 10**46)
        assert left < threshold(high) < threshold(low) < right
        if a == 1:
            assert Q(1, 2) < left < right < 1
            assert 1-(1+left)*high > 0 > 1-(1+right)*low
        else:
            assert 0 < left < right < Q(1, 20)
            assert Q(3, 4)-2*high-left*(4-8*high) > 0
            assert Q(3, 4)-2*low-right*(4-8*low) < 0
        print("PASS a =", a, "adjacent numerators", raw, int(raw)+1,
              "over 10^", len(raw), "minima 1 and 2")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    algebra()
    thresholds()
    print("PASS CCIX–CCX")
