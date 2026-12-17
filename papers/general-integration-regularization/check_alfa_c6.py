"""Alfa CCXXXIII–CCXXXVII. Run with Python 3 and mpmath.

Exact arithmetic for the last inequalities and counts. Complex quadrature
is a regression test only. No routine here estimates the full contour atlas.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, factorial
from mpmath import mp


def require(cond, detail="failed"):
    if not cond:
        raise ArithmeticError(detail)


def window(K, A):
    K, A = ceil(K), ceil(A)
    require(min(K, A) >= 0)
    M = 3 * (K + A) + 3
    return max(4 * A + 26, M + 6), 8 * A + 52, M


def log_bounds(x, terms=24):
    """For rational x > 1, use log x = 2 atanh((x-1)/(x+1))."""
    require(x > 1)
    z = F(x - 1, x + 1)
    low = 2 * sum(z**i / i for i in range(1, 2 * terms, 2))
    return low, low + 2 * z**(2 * terms + 1) / ((2 * terms + 1) * (1 - z*z))


def last_conditions(n, a1, B_bounds, k_lo, k_hi, M):
    """All parameters rational. Bound exp(-x) by 2**(-floor(x)).
    Compare bit lengths before shifting to avoid huge unnecessary integers.
    """
    def small(v, exponent):
        # v * 2**(-floor(exponent)) < 1
        e = exponent // 1
        if e > v.numerator.bit_length():
            return True
        return v.numerator < (v.denominator << e)

    alpha = min(F(1, 5), k_lo / 2) / 2
    b, B = B_bounds
    require(0 < b <= B and 0 < k_lo <= k_hi < F(1, 2) and a1 > 0)
    h = F(1, n)
    return (max(h, h*B) < F(1, 10**5)
            and 80 * B*h * (1 + B*B*h) < 1
            and 20 * h**6 < (b*h)**2
            and n > max(M + 11, 6*k_hi/alpha, 1)
            and small(max(F(1), F(1)/a1) * n**6 / b**6, alpha*n/k_hi)
            and small(320 * n**(M+11) / b**6, F(n)))


def final_step(K, A, a1, a_last, k_lo, k_hi):
    """Only n_* and the third term inside max (237.4), factored."""
    L, D, M = window(K, A)
    bounds = log_bounds(F(a_last, a1))
    n = 1
    while not last_conditions(n, a1, bounds, k_lo, k_hi, M):
        n *= 2
    for j in (1, 2, 3, 5, 10, 100):
        require(last_conditions(n*j, a1, bounds, k_lo, k_hi, M))
    A1 = max(1, a1 // 1) + 1
    return L, D, M, n, (A1*n, 2*ceil(n/k_lo)+2)


def r0_power(X_out, X_in, third_term):
    """Given actual upper log cutoffs from the proof, round (237.4) up to 2**k."""
    require(min(X_out, X_in) >= 1)
    factor, exponent = third_term
    return 1 + max(2*ceil(X_out)+2, 2*ceil(X_in)+2,
                   exponent + (factor-1).bit_length())


def exact_tests():
    cases = 0
    for K, A in product(range(41), repeat=2):
        L, D, M = window(K, A)
        H = 2*A+1
        require(L == ceil(max(3, (H+12)*2, M+6)))
        require(D == ceil(2*max(1, (H+12)*2)))
        require(2*A-L-1 <= -12 and 2*A-D//2 <= -12)
        require(L+1-M >= 6)
        cases += 1
    ex = final_step(1, 1, 1, 4, F(1, 3), F(2, 5))
    require(ex[:4] == (30, 60, 9, 262144))
    require(ex[4] == (524288, 1572866))
    # Synthetic log cutoffs only. No numerical claim about Q_in, Q_out.
    for x, y, z in product([1, 2, F(7, 3), 15], [2, 3, F(10, 3), 21], [1, 2, 3, 8, 11]):
        k = r0_power(x, y, (z, 6))
        bound = 2 * max(2**(2*ceil(x)+2), 2**(2*ceil(y)+2), z*2**6)
        require(2**(k-1) < bound <= 2**k)
    for K, A, ratio in product([0, 1, 8], [0, 2, 13],
                               [F(1001, 1000), F(3, 2), 4, 20, 200]):
        final_step(K, A, F(1, 10), F(ratio, 10), F(1, 3), F(2, 5))
    print("windows", cases, "last cutoffs", 46, "rounding", 80)
    print("example (L0, D, M, n*, (factor, exponent)), excluding Q_out and Q_in", ex)


def fredholm_tests():
    # 3 labels for windows and 1 for the exterior.
    # After row subtraction we gain one factor per repeated or exterior label.
    tests = 0
    for n in range(1, 10):
        counts = [0] * (n+1)
        for word in product(range(4), repeat=n):
            gain = n - len(set(word) - {3})
            counts[gain] += 1
            require(gain >= max(0, n-3))
            tests += 1
        for L, M in [(1, 1), (2, 3), (3, 7)]:
            A = 4*L*M
            t = F(1, 3*A)
            cost = (L*M)**n * sum(counts[g] * t**g for g in range(1, n+1))
            require(cost <= (A**3 * t if n <= 3 else A**3 * (A*t)**(n-3)))
    # div by j! converts Leibniz coefficients into plain convolution.
    for j in range(6):
        for i in range(j+1):
            require(F(factorial(j), factorial(i)*factorial(j-i)) / factorial(j)
                    == F(1, factorial(i)*factorial(j-i)))
    print("Fredholm words", tests, "Leibniz coefficients", 21)


def contour_tests():
    # Same coordinates as (36.1), b0=1, a1=1. Compare a compact integral
    # to the three sides of the rectangle and the upper cut, including
    # the case where the branch point is strictly inside [-d,0].
    mp.dps = 52
    Q = mp.mpf
    d, Y, Xc = Q(1)/1024, Q(1)/64, Q(3)/4
    worst, checks = Q(0), 0
    for k, theta in [(Q(1)/3, Q(0)), (Q(3)/8, d/3), (Q(2)/5, Q(1)/4)]:
        L = Q(2)
        q = mp.exp(L)*k*L*(1-theta)
        require(d**k < Q(1)/8)
        branch = -theta/(1-theta)
        def h(x):
            z = theta+(1-theta)*x
            y = mp.power(z, k) if mp.im(z) or mp.re(z) >= 0 else mp.power(-z, k)*mp.exp(mp.j*mp.pi*k)
            a = mp.exp(L*y)
            return mp.exp(-a) + (1+a/4)*mp.exp(-4*a)
        for w in [mp.mpc(1, 0), mp.mpc('0.2', 2), mp.mpc('0.1', 6)]:
            g = lambda x: mp.exp(q*w*x)*h(x)
            left = mp.quad(g, [-d, -d+mp.j*Y])
            top = mp.quad(g, [-d+mp.j*Y, Xc+mp.j*Y])
            up = mp.quad(g, [Xc, Xc+mp.j*Y])
            cut = mp.quad(g, [-d, branch, 0] if -d < branch < 0 else [-d, 0])
            native = mp.quad(g, [0, Xc])
            err = abs(native-(left+top-up-cut))/(1+abs(native))
            worst = max(worst, err)
            require(err < Q("1e-35"), err)
            checks += 1
            # Verify boundary cancellation by three integrations by parts.
            N = 3
            def J(x):
                return mp.exp(q*w*x)*sum((-1)**j*mp.diff(h, x, j)/(q*w)**(j+1) for j in range(N))
            remain = mp.quad(lambda x: mp.exp(q*w*x)*mp.diff(h, x, N), [Xc, Xc+mp.j*Y])
            err = abs(up+J(Xc)-J(Xc+mp.j*Y)-(-1/(q*w))**N*remain)/(1+abs(up))
            worst = max(worst, err)
            require(err < Q("1e-35"), err)
            checks += 1
    print("complex integral identities", checks, "max scaled residual", mp.nstr(worst, 6))


def saddle_tests():
    """Independent floating-point check of the coefficient of Re zeta.
    Average on an eastern semicircle. The substitution t=pi*(1-u*u)/2
    removes the endpoint square root. No asymptotic formula enters Newton.
    """
    import cmath as cm
    from math import pi, log, sin

    mp.dps = 45
    x, weights = mp.gauss_quadrature(48, "legendre")
    nodes = []
    for xi, wi in zip(x, weights):
        u = (1 + float(xi))/2
        t = pi*(1-u*u)/2
        z = cm.exp(1j*t/2)
        weight = float(wi)*u*z / (2*sin(pi*u*u/2))**.5
        nodes.extend([(z*z, weight/2), ((z*z).conjugate(), weight.conjugate()/2)])
    # Full arc = 1/pi times integral from -pi/2 to pi/2.
    # Positive half weight should be wi*u/(2*sqrt(2*sin(pi*u*u/2))).
    require(abs(sum(w for z, w in nodes)-1) < 1e-13)
    tests, worst = 0, 0
    for h, k, ratio in product([.001, .0001, .00001, .000001], [1/3, 1-2/pi, .4], [.02, .09]):
        s = h*ratio
        def H(w, B=0):
            z = cm.log(w)-B
            for _ in range(7):
                z = cm.log(w) - B + (1/k-1)*cm.log(1+k*h*z)
            return (cm.exp(cm.log(1+k*h*z)/k)-1)/h
        def residual(a, b):
            j0 = j1 = 0j
            for z, weight in nodes:
                w = a+b*z
                term = weight*(2/w-1-h*H(w))
                j0 += term
                j1 += w*term
            return j0.real, j1.real-2*(1-s)
        a, b = 0., 2.
        for _ in range(4):
            x0, y0 = residual(a, b)
            step = 1e-6
            dx, dy = residual(a+step, b)
            ex, ey = residual(a, b+step)
            dx, dy = (dx-x0)/step, (dy-y0)/step
            ex, ey = (ex-x0)/step, (ey-y0)/step
            jac = dx*ey-dy*ex
            a -= (x0*ey-y0*ex)/jac
            b -= (dx*y0-dy*x0)/jac
        require(max(map(abs, residual(a,b))) < 1e-11)
        arc = [(a+b*z, H(a+b*z), weight) for z, weight in nodes]
        for B in [log(2), log(4), log(9)]:
            xi = 0j
            for _ in range(9):
                w = a+1j*(b+xi*xi)
                hw = H(w)
                M = sum(weight*(2/(z*w)+h*(hz-hw)/(z-w)) for z, hz, weight in arc)
                D = 1j*cm.sqrt(2*b+xi*xi)*M
                xi = h*(hw-H(w,B))/D
            zeta = 1j*xi*cm.sqrt(2*b+xi*xi)
            err = abs(zeta.real/(2*B*h*h)-(2+pi*(k-1)/2+ratio))
            require(err < 15*h, (h, k, B, ratio, err))
            require(abs(zeta.imag/(2*B*h)-1) < 15*h)
            worst = max(worst, err)
            tests += 1
    print("saddle parameters", tests, "max scaled real residual", format(worst, ".6g"))


if __name__ == "__main__":
    exact_tests()
    fredholm_tests()
    contour_tests()
    saddle_tests()
