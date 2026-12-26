"""Lambda XIII a-c. Exact tests, then optional independent high precision checks.
Use Python 3.11+ with assertions. --numeric needs mpmath.
"""
from fractions import Fraction as F
from math import comb, factorial
from sys import argv

H = 3_000_175_332_800
B = F(9847, 10000)
ROWS = 9_571_776_972_686
STAGES = [(226_000_000_000_000, 0, 581, 191),
          (53_802_000_000_000, 581, 680, 153),
          (12_810_000_000_000, 680, 724, 143),
          (3_050_000_000_000, 724, 765, 135)]
G = [F(x, 43) for x in (43, 0, -213, 105, 294, -273, 0, 48, 0, -4)]
A, D = F(93, 100), F(34, 100)
w = [F(1, 4), (A + D) / 2, A * D + F(1, 2), (A + D) / 2, F(1, 4)]
norm = sum(x*x for x in w)
coef = [F(1)] + [2*sum(x*y for x, y in zip(w, w[j:]))/norm for j in range(1, 5)]


def floor_at(x, n=18):
    return F(x * 10**n // 1, 10**n)


def ceil_at(x, n=18):
    return -floor_at(-x, n)


def atan_bounds(d):
    x = F(1, d)
    s = sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(20))
    return s, s + x**41/41


a0, a1 = atan_bounds(5)
b0, b1 = atan_bounds(239)
pi0, pi1 = floor_at(16*a0 - 4*b1, 20), ceil_at(16*a1 - 4*b0, 20)


def log12(x):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    s = 2*sum(z**(2*j+1)/(2*j+1) for j in range(25))
    return s, s + 2*z**51/(51*(1-z*z))


def logs(x):
    x, j = F(x), 0
    assert x >= 1
    while x > 2:
        x /= 2
        j += 1
    lo, hi = log12(x)
    a, b = log12(F(2))
    return floor_at(lo+j*a), ceil_at(hi+j*b)


def convolution(p, q):
    out = [F(0)] * (len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def autocorrelation():
    # Integrate f(y+z) f(y-z) over [-1+z,1-z] as a polynomial of z.
    f = [F(1), F(0), F(-4, 3), F(0), F(1, 3)]
    result = [F(0)] * 10
    for i, x in enumerate(f):
        for j, y in enumerate(f):
            for r in range(i+1):
                for s in range(j+1):
                    h = i+j-r-s
                    if h % 2:
                        continue
                    v = 2*x*y*comb(i, r)*comb(j, s)*(-1)**s/(h+1)
                    for k in range(h+2):
                        result[r+s+k] += v*comb(h+1, k)*(-1)**k
    assert [v/result[0] for v in result] == G
    assert sum(coef) < 5 and norm == F(39_940_811, 25_000_000)
    assert sum(abs(x) for x in G) < 30
    assert 2*abs(G[2]) < 10
    # C^2 after extension by zero.
    for i in range(3):
        assert sum(G[j]*comb(j, i) for j in range(i, 10)) == 0


def bernstein_leaves(b, depth=0):
    if min(b) > 0:
        return 1
    assert depth < 10
    left, right = [b[0]], [b[-1]]
    while len(b) > 1:
        b = [(x+y)/2 for x, y in zip(b, b[1:])]
        left.append(b[0])
        right.append(b[-1])
    return bernstein_leaves(left, depth+1) + bernstein_leaves(right[::-1], depth+1)


def prime_certificate():
    # T_i(2y-1), for cos(v) = 2y-1.
    cheb = [[1], [-1, 2]]
    for i in range(2, 33):
        nxt = convolution(cheb[-1], [-2, 4])
        for j, x in enumerate(cheb[-2]):
            nxt[j] -= x
        cheb.append(nxt)
    total = F(0)
    for p, cents in [(2, 70), (3, 26), (5, 7), (7, 3)]:
        lo, hi = logs(p)
        poly = [F(-cents, 100)] + [F(0)] * 32
        for l in range(1, 9):
            v = floor_at(4*lo*(1-5*(l*hi/135)**2)/(p**l+1), 14)
            assert v > 0
            for j in range(5):
                for i, x in enumerate(cheb[j*l]):
                    poly[i] += v*coef[j]*x
        bern = [sum(poly[i]*F(comb(k, i), comb(32, i)) for i in range(k+1))
                for k in range(33)]
        print("prime", p, "Bernstein leaves", bernstein_leaves(bern))
        total += F(cents, 100)
    assert total == F(106, 100)


def integral(x, degree):
    # integral from 0 to 1 of G(z) times a Taylor polynomial for exp(x*z).
    return sum(x**j/factorial(j)*sum(g/(i+j+1) for i, g in enumerate(G))
               for j in range(degree+1))


def stage_certificate():
    euler_lo = sum(F(1, j) for j in range(1, 4097)) - logs(4097)[1]
    assert -euler_lo-logs(pi0)[0]-1-2*logs(2)[0]+F(60, 135**2) < F(-410, 100)
    prev, last = None, 0
    for Y, s, t, L in STAGES:
        assert s == last and 135 <= L <= 191
        if prev is not None:
            assert prev*5 >= 21*Y
        e, delta = F(s, 100000), F(t, 100000)
        assert e < delta and e <= F(724, 100000)
        x = L*e
        assert x <= F(3, 2)
        ep = integral(x, 20) + 5*x**21/factorial(21)
        left = 4*L*(coef[1]*integral(L*(e-delta), 19) - ep)
        gamma = sum(coef[j]*(logs(j*Y/(2*pi0))[1]+F(2, 10**6)) for j in range(1, 5))
        right = gamma-F(410+106, 100)+F(1, 10**5)
        assert left - right > F(8, 100)
        print("Y", Y, "LHS >", floor_at(left, 6), "RHS <", ceil_at(right, 6),
              "margin >", float(floor_at(left-right, 6)))
        prev, last = Y, t
    assert B == 1-2*delta and B*Y > H
    assert F(5*10**10 * 21**4 * 3, STAGES[-2][0]**2) < F(1, 10**7)
    assert F(4*4*200*2*10, H) < F(1, 10**7)
    assert (ROWS+1)*B < pi0*H < pi1*H < (ROWS+2)*B
    assert B/H**2 < F(1094, 10**28) and B**2/(4*H**2) < F(2694, 10**29)
    print("r <=", ROWS, "extra", ROWS - 9_555_086_864_625)


def determinant(a):
    a = [row[:] for row in a]
    v = F(1)
    for j in range(len(a)):
        if not a[j][j]:
            k = next((i for i in range(j+1, len(a)) if a[i][j]), None)
            if k is None:
                return F(0)
            a[j], a[k] = a[k], a[j]
            v = -v
        v *= a[j][j]
        for i in range(j+1, len(a)):
            q = a[i][j] / a[j][j]
            if q:
                for k in range(j+1, len(a)):
                    a[i][k] -= q * a[j][k]
    return v


def division(q, n):
    assert q[0] == 1
    q = list(q) + [0]*(n+1)
    d = [0]
    for j in range(1, n+1):
        d.append(-j*q[j]-sum(q[i]*d[j-i] for i in range(1, j)))
    return d


def algebra():
    c, d = F(504, 4225), F(16, 4225)
    assert 1-c-6*d > 0
    h = [F(1)]
    e = [F(1, 2**j*factorial(j)) for j in range(21)]
    for j in range(1, 21):
        h.append(e[j]+c*h[-1]-(d*h[-2] if j >= 2 else 0))
    assert min(h[:20]) > 0 and -6 < 10**22*h[20] < -5
    beta = [x+(c*e[i-1] if i else 0)+(d*e[i-2] if i > 1 else 0)
            for i, x in enumerate(e)]
    mat = [[beta[1+j-i] if 1+j >= i else F(0) for j in range(20)] for i in range(20)]
    assert determinant(mat) == h[20]
    print("D(1,20)/beta0^20 for the model", float(h[20]))
    # Test (12)-(13) and the two-scale maximum with rational conjugate pairs.
    q = [F(1), -F(1)]
    pairs = [(F(1, 8), 3), (F(1, 4), 6)]
    assert pairs[0][0]/3 == pairs[1][0]/6
    assert len({x/(x*x+y*y) for x, y in pairs}) == 2
    a = F(5)
    for x, y in pairs:
        for xx in (x, -x):
            den = (a-xx)**2 + y*y
            q = convolution(q, [1, -2*a*(a-xx)/den, a*a/den])
    N = 14
    q += [0]*(2*N+1)
    m = division(q, 2*N)
    def entry(i, j):
        if min(i, j) < 0:
            return 0
        return sum(q[i-r]*q[j-s]*m[r+s+1] for r in range(i+1) for s in range(j+1))
    for i in range(N):
        for j in range(N):
            assert entry(i-1, j)-entry(i, j-1) == (j-i)*q[i]*q[j]
    for k in range(1, 2*N-1):
        x, y, z = m[k:k+3]
        assert x*(z-2*y+x+z/k)-(y-x)**2 == (1+F(1, k))*x*z-y*y
    print("triangular division, congruence, Toda OK")


def test_bounds():
    # Finite constants from XIII §8 and XIII c §3, using rationals only.
    assert 9*10**24 * B/H**2 < F(99, 100)
    assert 50*4**3 * F(1, 10**6) + F(12, 10**108) < F(33, 10000)
    assert F(496, 1000)*F(492, 1000) - F(4, 1000)**2 > F(24, 100)
    assert F(10**12, 1600) > 14*logs(10**12)[1] + logs(10)[1]
    assert logs(17)[1] < 3 and logs(2)[0] > F(2, 3)
    assert STAGES[-1][0] == 3_050_000_000_000
    bounds = [F(10)]
    for j in range(1, 5):
        bounds.append(10+sum(comb(j, h)*bounds[j-h]/2**h for h in range(1, j+1)))
    assert max(bounds) < 1000
    assert (2*191*16+6*8)*30*1000 < 10**10
    assert F(4*(10**6+1)**2+1, 2*H*H) < F(1, 10**6)
    assert 2*exp_upper(F(3, 2)) < 10
    print("finite test constants OK")


def exp_upper(x):
    assert 0 < x <= F(3, 2)
    return sum(x**j/factorial(j) for j in range(10)) + 2*x**10/factorial(10)


def diagnostics():
    # No interval claim. Compare values obtained through three different paths.
    import mpmath as mp
    mp.mp.dps = 85
    kmax, a = 8, mp.mpf(9)
    def xi(s):
        return s*(s-1)*mp.power(mp.pi, -s/2)*mp.gamma(s/2)*mp.zeta(s)/2

    z = mp.mpf('0.5')+a
    q = mp.taylor(lambda t: (1-t)*xi(z-a*t)/xi(z), 0, kmax)
    m = division(q, kmax)
    X, W = mp.gauss_quadrature(116, 'legendre')
    beta = [mp.mpf(0)]*46
    for v, w0 in zip(X, W):
        u = 3*(1+v)/4
        x = mp.pi*mp.exp(4*u)
        phi = mp.exp(u)*sum(x*n*n*(2*x*n*n-3)*mp.exp(-x*n*n) for n in range(1, 9))
        val = 3*w0*phi/4
        for j in range(len(beta)):
            beta[j] += val
            val *= (2*a*u)**2/((2*j+1)*(2*j+2))
    q1 = [(-1)**i * sum(t*comb(2*j+1, i) for j, t in enumerate(beta))/sum(beta)
          for i in range(kmax+1)]
    m1 = division(q1, kmax)
    gamma = [mp.mpf(0), mp.mpf(0)] + [(a/2)**l*mp.zeta(l, 1+z/2)
                                         for l in range(2, kmax+1)]
    m2 = [1+(a/(z-1))**l-gamma[l] for l in range(kmax+1)]
    m3 = [(a/(z-1))**l for l in range(kmax+1)]
    sieve = bytearray([1])*50001
    for i in range(2, 224):
        if sieve[i]:
            for n in range(i*i, 50001, i):
                sieve[n] = 0
    primes = [i for i in range(2, 50001) if sieve[i]]
    for p in primes:
        logp = mp.log(p)
        n, power = p, 1
        while n <= 50000:
            val = a*logp*n**(-z)
            for l in range(2, kmax+1):
                val *= a*power*logp/(l-1)
                m2[l] -= val
                if power == 1:
                    m3[l] -= val
            power += 1
            n *= p
    err_theta = max(abs(m[i]-m1[i]) for i in range(2, kmax+1))
    err_pp = max(abs(m[i]-m2[i]) for i in range(2, kmax+1))
    print("discrepancies vs Taylor: theta", mp.nstr(err_theta, 5),
          "prime powers", mp.nstr(err_pp, 5))
    assert err_theta < mp.mpf('1e-23') and err_pp < mp.mpf('1e-22')
    # Gram identity checked at a shared numerical cutoff (not the full sums).
    k = 6
    gram = mp.matrix([[1, 1/(1-1/(2*a))],
                      [1/(1-1/(2*a)), (1+1/mp.mpf(k))/(1-1/(2*a))**2]])
    gram *= (1-1/(2*a))**(-k)
    for p in primes:
        t = a*mp.log(p)
        y = mp.matrix([1, t/k])
        gram -= t**k*p**(-z)/factorial(k-1)*(y*y.T)
    assert abs(mp.det(gram)-(m3[k]*(1+1/mp.mpf(k))*m3[k+2]-m3[k+1]**2)) < mp.mpf('1e-75')
    # Gaussian kernel: compare pivots across shifts by directly forming both matrices.
    for t in (mp.mpf(0), mp.mpf('1.5'), mp.mpf(9)):
        m0, p = 18, 12
        vals = {0: mp.exp(-t*t/2), 1: mp.sqrt(mp.pi/2)*mp.erfc(t/mp.sqrt(2))}
        for l in range(2, m0+1):
            vals[l] = (vals[l-2]-t*vals[l-1])/(l-1)
        for l in range(-1, -12, -1):
            vals[l] = t*vals[l+1]+(l+1)*vals[l+2]
        basis = mp.eye(p)
        for l in range(m0, m0-5, -1):
            mat = mp.matrix([[vals[l-i-j] for j in range(p)] for i in range(p)])
            if l == m0:
                for i in range(p):
                    for j in range(i):
                        basis[i, :] -= (-1)**j*(basis[i, :]*mat*basis[j, :].T)[0]*basis[j, :]
                    s = (basis[i, :]*mat*basis[i, :].T)[0]
                    assert s*(-1)**i > 0
                    basis[i, :] /= mp.sqrt(abs(s))
            else:
                M = basis*mat*basis.T
                C = mp.zeros(p)
                for i in range(p):
                    if i:
                        C[i, i-1] = (-1)**(i-1)*M[i, i-1]/C[i-1, i-1]
                    assert (-1)**i*M[i, i] > 0
                    C[i, i] = mp.sqrt((-1)**i*M[i, i]+C[i, i-1]**2)
                basis = C**(-1)*basis
            err = mp.norm(basis*mat*basis.T-mp.diag([(-1)**i for i in range(p)]))
            assert err < mp.mpf('1e-38')
    print("Gram formula and Gaussian congruences OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    autocorrelation()
    prime_certificate()
    stage_certificate()
    algebra()
    test_bounds()
    if "--numeric" in argv:
        diagnostics()
