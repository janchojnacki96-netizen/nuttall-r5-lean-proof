"""Interval witness for f(t)=exp(-exp(t^(3/2))), m=198, r=101.

Use Python 3 and mpmath. All inequalities use integers and directed
rounding. The mpmath inverse only proposes an integer multiplier.
"""
from math import comb, factorial
import mpmath as mp

if not __debug__:
    raise RuntimeError("Run without -O")

S = 10**420
N = 360
R = 101
M = 2*R-4
D = 96


def up(z, d):
    assert d > 0
    return -((-z)//d)


def product(x, y):
    p = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1])
    return min(p)//S, up(max(p), S)


def exponential(x):
    # Positive x, reduce to x/1024 in [0,1] and square ten times.
    assert 0 <= x[0] <= x[1] <= 1024*S
    lo = hi = term_lo = term_hi = S
    for j in range(1, 251):
        term_lo = term_lo*x[0]//(1024*j*S)
        term_hi = up(term_hi*x[1], 1024*j*S)
        lo += term_lo
        hi += term_hi
    y = (lo, hi+term_hi)
    for _ in range(10):
        y = product(y, y)
    return y


def exp_negative(x):
    lo, hi = exponential(x)
    return S*S//hi, up(S*S, lo)


def local_coefficients(i):
    # z=(i+u)/32, A=exp(z^3), h=exp(-A).
    v = i**3*S//32**3
    assert v*32**3 == i**3*S
    a = [exponential((v, v))]
    h = [exp_negative(a[0])]
    for j in range(1, N):
        parts = ((3*i*i, 1), (6*i, 2), (3, 3))
        low, high = [sum(c*a[j-l][k] for c,l in parts if j >= l)
                     for k in (0,1)]
        a.append((low//(32**3*j), up(high, 32**3*j)))
        low = high = 0
        for l in range(1, j+1):
            x, y = product(a[l], h[j-l])
            low -= l*y
            high -= l*x
        h.append((low//j, up(high,j)))
    return h


def local_integrals(i):
    h = local_coefficients(i)
    # Integrate u^k times the polynomial on [-1,1].
    values = []
    for k in range(2*M):
        low = high = 0
        for j in range(k % 2, N, 2):
            low += (2*h[j][0])//(j+k+1)
            high += up(2*h[j][1], j+k+1)
        values.append((low, high))
    # On this interval z/2=(i+u)/64 and dz=du/32.
    powers = [i**j for j in range(2*M)]
    for l in range(1, M+1):
        p = 2*l-1
        low = high = 0
        for k in range(p+1):
            weight = comb(p,k)*powers[p-k]
            low += weight*values[k][0]
            high += weight*values[k][1]
        yield low//(32*64**p), up(high, 32*64**p)


def enclosures():
    moments = [[0,0] for _ in range(M+1)]
    for i in range(1, 60, 2):
        for l, (a,b) in enumerate(local_integrals(i), 1):
            moments[l][0] += a
            moments[l][1] += b
    # Cauchy bound on |u|=4, total length <2. Tail from z=15/8.
    error = up(8*S, 3*4**N)
    t = 15**3*S//8**3
    assert exponential((t,t))[0] > 660*S
    assert exp_negative((660*S,660*S))[1] < S//10**280
    out = [exp_negative((S,S))]
    for l in range(1, M+1):
        low, high = moments[l]
        factor, den = D**l, factorial(l-1)
        out.append(((low-error)*factor//den,
                    up((high+error+S//10**280)*factor,den)))
    assert all(0 < low <= high for low,high in out)
    return out


def certify(a):
    # Entries of B are the proposed inverse multiplied by S and rounded.
    # No accuracy assumption on the proposal is used in the test below.
    dim = R-1
    mp.mp.dps = 240
    mat = mp.matrix(dim)
    for i in range(dim):
        for j in range(dim):
            low, high = a[M-i-j]
            mat[i,j] = mp.mpf(low+high)/(2*S)
    inv = mat**-1
    B = [[int(mp.nint(inv[i,j]*S)) for j in range(dim)] for i in range(dim)]
    norm = 0
    for i in range(dim):
        rowsum = 0
        for j in range(dim):
            low = high = -(S*S) if i == j else 0
            for k, weight in enumerate(B[i]):
                p, q = a[M-k-j]
                low += weight*(p if weight >= 0 else q)
                high += weight*(q if weight >= 0 else p)
            assert low <= high
            rowsum += max(abs(low),abs(high))
        norm = max(norm, rowsum)
    print("Upper bound for ||BA/S-I||_infinity in units 10^(-40):",
          up(norm*10**40,S*S), flush=True)
    assert norm * 10**38 < S*S
    assert (R, M, M-2*(dim-1)) == (101,198,0)
    print("XXXIV: leading block 100 is nonsingular at zero.")
    print("By the sign argument in XXXIV section 4, m_f(101) >= 199.")


if __name__ == "__main__":
    certify(enclosures())
