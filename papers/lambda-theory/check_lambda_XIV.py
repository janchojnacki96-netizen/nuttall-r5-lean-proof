"""Reproduce the rational bounds in Lambda XIV b. No floating point inputs."""
from fractions import Fraction as F
from math import comb, factorial, lcm

from check_lambda_XIII import (G, H, ROWS, STAGES, autocorrelation,
                               ceil_at, floor_at, logs, pi0, pi1,
                               prime_certificate, stage_certificate)

# Coefficients in cos(jT u) cos(h omega u), divided by SCALE.
SCALE = 10**8
A = [
    [23346113,39736187,24224323,10021380,2436815,237182,0],
    [39644744,67268823,40500150,16258710,3665862,282889,16543],
    [23848794,39974249,22999149,8259467,1346018,0,49293],
    [9446054,15355720,7889399,2059185,0,0,83021],
    [1967189,2926234,1045469,0,0,165121,77280],
    [31442,0,0,170160,291739,191706,35335],
    [0,88638,253039,324308,231440,76070,2865],
    [30153,101406,141343,118153,50003,2084,0],
]
FREQ = F(24,5)
STEPS = [(22_000_000_000_000, 581, 715, 400),
         (3_050_000_000_000, 715, 782, 363)]
WIDTH = F(98436,100000)
LAST = int(pi0*H/WIDTH)-1


def chebyshev(n):
    # Power coefficients of T_i(2x-1).
    t = [[1], [-1, 2]]
    for i in range(2, n+1):
        p = [0]*(i+1)
        for j, a in enumerate(t[-1]):
            p[j] -= 2*a
            p[j+1] += 4*a
        for j, a in enumerate(t[-2]):
            p[j] -= a
        t.append(p)
    return t


def bernstein_table(n):
    # All rows use the same positive scaling.
    den = lcm(*(comb(n, i) for i in range(n+1)))
    return [[sum(c*comb(j, i)*(den//comb(n, i)) for i, c in enumerate(t))
             for j in range(n+1)] for t in chebyshev(n)]


def halves(b):
    # de Casteljau at 1/2, clear denominators by 2**degree.
    n = len(b)-1
    left, right = [], []
    while b:
        left.append(b[0] << n)
        right.append(b[-1] << n)
        b = [x+y for x, y in zip(b, b[1:])]
        n -= 1
    return left, right[::-1]


def children(B):
    first, second = zip(*(halves(v) for v in B))
    for matrix in (first, second):
        a, b = zip(*(halves(col) for col in zip(*matrix)))
        yield list(zip(*a))
        yield list(zip(*b))


def check_pos(B, depth=0):
    if all(min(b) > 0 for b in B):
        return 1, depth
    assert min(B[0][0], B[0][-1], B[-1][0], B[-1][-1]) > 0
    assert depth < 22
    if len(B) == 1:
        sub = [check_pos([v], depth+1) for v in halves(B[0])]
    else:
        sub = [check_pos(v, depth+1) for v in children(B)]
    return sum(s[0] for s in sub), max(s[1] for s in sub)


def check_phase():
    assert all(min(row) >= 0 for row in A)
    assert sum(map(sum, A)) < 5*SCALE
    assert sum(A[0]) == 100002000
    x, y = bernstein_table(7), bernstein_table(6)
    rows = [[sum(c*z for c,z in zip(row, col)) for col in zip(*y)] for row in A]
    B = [[sum(row[j]*z for row, z in zip(rows,col)) for j in range(7)]
         for col in zip(*x)]
    print("P: (leaves, depth)", check_pos(B))
    print("P1: (leaves, depth)", check_pos([rows[1]]))


def cos_bounds(r, lo, hi):
    # Cosine decreases on [0,3/2]. Taylor polynomials at rounded endpoints.
    assert 0 <= r*lo <= r*hi <= F(3,2)
    def partial(t, N):
        return sum((-1)**i*t**(2*i)/factorial(2*i) for i in range(N+1))
    return floor_at(partial(r*hi, 11)), ceil_at(partial(r*lo, 12))


def check_prime(L):
    # Each coefficient of cos(l*j*x) has an absolute rounding error.
    # After scaling by 10**14 we use a lower endpoint and subtract
    # a uniform absolute error from the constant coefficient.
    table = bernstein_table(56)
    unit = 10**14
    total = 0
    for p, milli in [(2,750), (3,290), (5,90), (7,45)]:
        lo, hi = logs(p)
        weights = [0]*57
        err = 0
        for l in range(1,9):
            fl = 4*lo*(1-5*(l*hi/L)**2)/(p**l+1)
            fu = 4*hi*(1-5*(l*lo/L)**2)/(p**l+1)
            assert fl > 0
            bounds = [cos_bounds(h*l*FREQ/L, lo, hi) for h in range(7)]
            for j, row in enumerate(A):
                L0, U0 = [sum(a*b[i] for a,b in zip(row,bounds))/SCALE
                          for i in range(2)]
                assert L0 >= 0
                low = (unit*L0*fl)//1
                high = -((-unit*U0*fu)//1)
                weights[j*l] += low
                err += high-low
        assert err < unit//10**8
        weights[0] -= err + milli*(unit//1000)
        B = [sum(w*c for w,c in zip(weights,col)) for col in zip(*table)]
        print("prime", p, "L", L, "Bernstein", check_pos([B]))
        total += milli
    return F(total, 1000)


ORDER = 124
MOMENTS = [sum(x/(j+i+1) for i,x in enumerate(G)) for j in range(ORDER+1)]
ERROR = F(21*30**(ORDER+1), factorial(ORDER+1))


def oscillatory_integral(x, h):
    y = FREQ*h
    assert x < 3 and x*x+y*y <= 900 and ERROR < F(1,10**18)
    real, imag, value = F(1), F(0), MOMENTS[0]
    for j in range(1, ORDER+1):
        real, imag = (real*x-imag*y)/j, (real*y+imag*x)/j
        value += real*MOMENTS[j]
    return floor_at(value-ERROR), ceil_at(value+ERROR)


def upper_gamma(Y,L):
    omega = FREQ/L
    val = sum(F(a,SCALE)*(-F(41,10)+18*(omega*h)**2)
              for h,a in enumerate(A[0]))
    assert 6*omega < F(1,10)
    assert F(4*(10**6+1)**2+1, 2*H*H)+F(1,10*H) < F(1,10**6)
    return val+sum(F(sum(A[j]),SCALE)*(logs(j*Y/(2*pi0))[1]+F(2,10**6))
                   for j in range(1,8))


def estimate(U,Y,old,new,L):
    e, d = F(old,10**5), F(new,10**5)
    assert U > 7*Y and e < d and e*L < 3 and 360 <= L <= 400
    assert U >= 22*10**12 and F(U, U-7*Y-F(1,10)) < 40
    assert F(3*5*10**11*40**4,U**2) < F(1,10**7)
    assert F(4*5*84, H-F(1,10)) < F(1,10**7)
    upper = sum(F(a,SCALE)*oscillatory_integral(L*e,h)[1] for h,a in enumerate(A[0]))
    lower = sum(F(a,SCALE)*oscillatory_integral(L*(e-d),h)[0] for h,a in enumerate(A[1]))
    lhs = 4*L*(lower-upper)
    rhs = upper_gamma(Y,L)-check_prime(L)+F(1,10**5)
    print("Y",Y,"LHS >",float(floor_at(lhs,7)), "RHS <",float(ceil_at(rhs,7)),
          "margin >",float(floor_at(lhs-rhs,7)))
    assert lhs-rhs > F(3,100)


def new_bound():
    # Needed only for the first row of the previous certificate.
    autocorrelation()
    prime_certificate()
    stage_certificate()
    check_phase()
    bounds = [F(42)]
    for j in range(1,5):
        bounds.append(42+sum(comb(j,h)*bounds[j-h]/2**h for h in range(1,j+1)))
    assert max(bounds) < 5000
    assert (2*400*16+6*8)*30*5000 < 10**11
    U, _, last, _ = STAGES[0]
    for Y, old, target, L in STEPS:
        assert old == last
        estimate(U,Y,old,target,L)
        U,last=Y,target
    assert WIDTH == 1-F(2*last,100000) and WIDTH*Y > H
    assert (LAST+1)*WIDTH < pi0*H < pi1*H < (LAST+2)*WIDTH
    assert LAST == 9_575_083_084_445 and LAST-ROWS == 3_306_111_759
    print("new r <=",LAST,"added rows",LAST-ROWS)
    print("v bound",float(WIDTH/H**2),"exponent <=",float(WIDTH**2/(4*H**2)))


def test_constants():
    # XIV §§5,7,8,9. Used only after the angular certificate.
    t = WIDTH/(2*H)
    d, P = 2*t*t, 2*pi1*t
    assert pi1/6-F(1,2) < F(1,40)
    assert F(1,2)-F(1,320)-F(36,80)>0 and pi1/6 < logs(2)[0]
    # exp(z) <= 1/(1-z), 0<=z<1.
    assert d/(1-P) < F(5383,10**29)
    assert d*P/(1-P) < F(555,10**40)
    assert d*d/(1-d) < F(3,10**51)
    assert t/pi0 < F(5222,10**17)
    assert 19_150_166_168_893*t < pi0
    assert STEPS[-1][0]**2 - H**2/WIDTH > 1 and WIDTH**2/4 > F(1,8)
    X = 10000
    assert F(X,64) > logs(30)[1]+14*logs(X)[1]
    assert F(X**2,40) > logs(200)[1]+13*logs(X)[1]
    assert logs(16)[1] < F(278,100)
    assert -4+F(378,100)+logs(16000)[1]/1000 < -F(1,6)
    assert F(4,5)**5 > F(1,4)
    K = int((H*H/WIDTH)**3)
    assert 76457*10**70 < K < 76458*10**70
    print("first contact, adjacent gap, and block length OK")
    print("certified whole k interval from 10**12 to", K)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    new_bound()
    test_constants()
