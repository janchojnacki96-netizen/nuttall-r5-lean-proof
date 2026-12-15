"""Finite checks for the all-order angular correction. Needs python-flint.
Uses limiting half-order traces with a toy even perturbation. No sign tests.
"""
from math import comb, factorial, prod
from fractions import Fraction as Q
from flint import arb, ctx

if not __debug__:
    raise SystemExit("Run without -O")


def moments(n):
    # T_i at h=1/2, epsilon=0 by integration of the constant term.
    T = {}
    for i in range(1, n+1):
        a = Q(0)
        for j in range(i//2+1):
            # Integral of x^(i-2j) * (1-x^2)^j over [0,1].
            integral = Q(2**j*factorial(j),
                         prod(i-2*j+2*k+1 for k in range(j+1)))
            a += Q((-1)**j*comb(i, 2*j)*comb(2*j, j), 2*4**j)*integral
        T[i] = a
        if not i % 2:
            assert a==0
    assert (T[1], T[3], T[5]) == (Q(1,4), -Q(1,16), Q(1,32))
    print("Limiting traces: T1, T3, T5 and all even through",n,"exact")
    return T


def example(A,T):
    n = 2*int(arb(A).log().ceil().unique_fmpz())+2
    J = n-1
    nu = arb(10)**34   # model scale only
    B = arb(A)/10000
    R = 40*B
    alpha = arb("2e-6")/(B*B)
    k = nu/(10*arb(A).log())
    # Toy phase G, linear and cubic constants as in the actual model.
    g = {}
    for j in range(1,J+1):
        Tj = arb(T[j].numerator)/T[j].denominator
        if j%2:
            g[j] = 2*nu*A*Tj*(arb(4)/A)**j/j
        else:
            g[j] = nu*(arb(2)/A)**j/j
    assert (g[1]-2*nu).contains(0)
    assert (3*A**2*g[3]+8*nu).contains(0)
    # Exact coefficient rule for the composition t -> t/(1-alpha*t).
    M = {}
    for l in range(3,J+1,2):
        a = -k*alpha**l/l-sum(g[j]*comb(l-1,j-1)*alpha**(l-j)
                               for j in range(1,l+1))
        M[l] = -l*(R**l)*a/2
    M[1] = sum(l*abs(z) for l,z in M.items())
    points = [arb.pi()*(2*i+1-n)/(2*n) for i in range(n)]
    W = [2*sum(m*(l*x).cos() for l,m in M.items())/n for x in points]
    assert all(0<w and w<4*M[1]*x.cos()/n for x,w in zip(points,W))
    counts = [int(w.floor().unique_fmpz()) for w in W]
    assert counts==counts[::-1]
    assert sum(a/x.cos() for a,x in zip(counts,points))<4*M[1]
    for l,m in M.items():
        exact = sum(w*(l*x).cos() for w,x in zip(W,points))
        assert (exact-m).contains(0) and (exact-m).rad()<arb("1e-50")
        rounded = sum(a*(l*x).cos() for a,x in zip(counts,points))
        assert abs(rounded-m)<n
    print("A=10^%d scale=linear n=%d angular moments, rounding and sector bound OK" %
          (len(str(A))-1,n))


if __name__=="__main__":
    ctx.prec = 512
    T = moments(128)
    for A in (10**6,10**12,10**24):
        example(A,T)
