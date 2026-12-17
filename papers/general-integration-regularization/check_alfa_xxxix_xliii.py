"""Independent finite calculations for Alfa XXXIX--XLIII. Python 3 + mpmath.
The contour estimates, uniform remainders and asymptotic signs require separate proofs.
"""
import math
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from mpmath import mp

mp.dps = 65


def endpoints():
    # Solve (30.1) before expanding anything. This tests the leading model only.
    for scale in [mp.mpf(".3"), mp.mpf("1.0"), mp.mpf("3.0")]:
        errors = []
        for j in [5, 8, 11]:
            e = mp.mpf(10)**-j
            h = scale*e
            lam = 2+2*e-h
            lo, hi = mp.mpf(2), mp.mpf(3)
            for _ in range(190):
                R = (lo+hi)/2
                D = R-lam*R/(2+e*R)
                if 2/R > 1+e*mp.log(D):
                    lo = R
                else:
                    hi = R
            a = 2*D-R
            b = mp.sqrt(R*R-a*a)
            A = mp.mpc(a,b)
            cost = -mp.re(A+e*A*(mp.log(A)-1))
            gamma = 2*(lam-1)+e**2
            r0 = 1+e*mp.log(2)-e**2
            total = cost+gamma*(mp.log(gamma/(r0*R))-1)+2*e
            errors.append(max(abs(b*b/(8*h)-1),abs(total/(-2*h)-1)))
        assert errors[2] < errors[1] < errors[0] and errors[2] < mp.mpf(".0002")
        print("model (39.2),(39.9) h/e",float(scale),"last relative error",
              mp.nstr(errors[-1],6))

    # Actual power H, evaluating the difference from the tangent bound (40.5).
    for k in (2,3,7):
        e = mp.mpf("0.00001")
        L = 1/(k*e)
        H = lambda z: k*L*(mp.power(1+z/L,mp.mpf(1)/k)-1)
        for t in (1,3,6):
            w = mp.mpc(-2,t*mp.sqrt(e))
            z = mp.findroot(lambda x:x-mp.log(w)-(mp.mpf(1)/k-1)*mp.log(1+x/L),mp.log(w))
            W = mp.exp(z)
            for s in (-z.imag,-1,mp.mpf("0.1"),1,2*mp.pi,10*mp.pi,1/mp.sqrt(e)):
                dz = s*mp.j
                diff = mp.re(w*(H(z+dz)-H(z))-W*(mp.exp(dz)-1))
                upper = W.real*(1-mp.cos(s))-W.imag*(s-mp.sin(s))
                assert diff <= upper < 0
    print("vertical bound (40.5): 63 comparisons")


def contact():
    P = mp.pi/2
    y0 = P/mp.sqrt(2)
    for k in [mp.mpf(".125"),mp.mpf(".25"),1-2/mp.pi,mp.mpf(".49")]:
        coeff = lambda B:(k-1)*(P-2*mp.log(2))-P*k*(k-1)*(mp.log(2)-B/2)
        assert coeff(mp.log(4)) > coeff(mp.log(9)) > coeff(mp.log(25))
        def cost(v):
            return (2*mp.cosh(v)*mp.atan(mp.exp(-v))
                    -P*mp.exp(-(1-k)*v)*mp.cosh(v)**k)/v
        for v in [mp.mpf(".1"),1,3,10]:
            X = 1-mp.tanh(v)
            ell = 1/mp.sqrt(X*(2-X))
            A3 = mp.acosh(ell)-mp.sqrt(1-ell**-2)
            direct = ell*(mp.acos(1-X)-P*X**(1-k))/(1+A3-X)
            assert abs(cost(v)-direct) < mp.mpf("1e-50")
        witness = max(cost(mp.mpf(j)/100) for j in range(1,4001))
        assert witness > max(0,P*(1-k)-1)
        print("(41.8) k",mp.nstr(k,7),"sampled lower bound",mp.nstr(witness,9))
    root = mp.findroot(lambda x:y0*(1+x)*mp.exp(-x)-1, .6)
    lim = 1/(1+root)
    assert abs((1-y0*mp.exp(-root))/root-lim) < 1e-58
    print("(41.9) x*, limiting coefficient",mp.nstr(root,10),mp.nstr(lim,10))
    for j in (5,8,11):
        delta = mp.mpf(10)**-j
        k = (1-delta)/2
        v = root/delta
        ratio = (2*mp.cosh(v)*mp.atan(mp.exp(-v))
                 -P*mp.exp(-(1-k)*v)*mp.cosh(v)**k)/root
        assert abs(ratio-lim) < 2*delta
    d = y0-1
    for X in (10,30,100):
        z = mp.findroot(lambda z:X*z-mp.sqrt(y0**2+z**2)+1+z*mp.asinh(z/y0),d/X)
        z5 = d/X-d**2/(2*y0*X**3)+(d**3/(2*y0**2)+d**4/(24*y0**3))/X**5
        assert abs(z-z5)*X**7 < mp.mpf(".001")
    print("Sra 72 scalar expansion check, leading coefficient",mp.nstr(4*d,12))


def operator(p,c):
    """Polynomial in ascending powers after applying A and removing g."""
    return [(-c-i)*x+(p[i-1] if i else 0) for i,x in enumerate(p)]+[p[-1]]


def bareiss(a):
    a = [row[:] for row in a]
    prev = 1
    for k in range(len(a)-1):
        pivot = a[k][k]
        assert pivot
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                a[i][j], rem = divmod(pivot*a[i][j]-a[i][k]*a[k][j],prev)
                assert not rem
        prev = pivot
    return a[-1][-1]


def pascal():
    count = 0
    def det(p,x,c,j):
        values = []
        for _ in range(2*j-1):
            values.append(sum(b*x**i for i,b in enumerate(p)))
            p = operator(p,c)
        return (-1)**(j*(j-1)//2)*bareiss([values[i:i+j] for i in range(j)])
    for s in range(1,5):
        for nodes in combinations(range(7),s):
            p = [1]
            for N in nodes:
                p = operator(p,-N)
            vand = math.prod(b-a for a,b in combinations(nodes,2))
            for j in range(1,8):
                for x,c in [(1,-2),(3,4)]:
                    M = [[sum(math.perm(N,b+i)*math.comb(j,i)*x**(j-i)
                              for i in range(j+1)) for b in range(s)] for N in nodes]
                    assert det(p,x,c,j)*vand == bareiss(M)*det([1],x,c,j) > 0
                    count += 1
    print("(42.8) exact integer determinant comparisons",count)


def linear():
    # Use A powers (row and column signs cancel). Compare derivatives of I^m f, and monic moment polynomial.
    count = negative = 0
    for beta,u,x in [(mp.mpf(".25"),mp.mpf(".75"),mp.mpf(".5")),
                     (mp.mpf("1.5"),mp.mpf(".1"),mp.mpf("2")),
                     (mp.mpf("-.5"),mp.mpf("1.5"),mp.mpf("1")),
                     (mp.mpf("-1.5"),mp.mpf("-.5"),mp.mpf("1"))]:
        c = beta+u
        @lru_cache(None)
        def moment(i,l):
            return mp.diff(lambda b:x**(-b)*mp.gammainc(c+i+b,x,mp.inf),0,l)
        def tau(m,j,f):
            vals = []
            for h in range(m,0,-1):
                M = moment(1,h-1)-beta*moment(0,h-1) if f else moment(0,h-1)
                vals.append(M/(mp.factorial(h-1)*x**c))
            poly = [-beta,1] if f else [1]
            for h in range(2*j-1-m):
                vals.append(mp.exp(-x)*mp.polyval(poly[::-1],x))
                poly = operator(poly,c)
            return (-1)**(j*(j-1)//2)*mp.det(mp.matrix([vals[i:i+j] for i in range(j)]))
        for m in range(4):
            for j in range(1,11):
                if beta<0 and j-m<3:
                    continue
                n = min(m,j)
                d = j-n
                ell = m-n
                def w(i,l):
                    return mp.fsum(mp.binomial(d,h)*(-x)**(d-h)*moment(i+h,l+ell)
                                   for h in range(d+1))
                Q = []
                if n:
                    Q = list(mp.lu_solve(mp.matrix([[w(i,l) for i in range(n)]
                                     for l in range(n)]),mp.matrix([-w(n,l) for l in range(n)])))
                Q += [mp.mpf(1)]
                coeff = [(i+h,v*mp.binomial(d,h)*(-x)**(d-h))
                          for i,v in enumerate(Q) for h in range(d+1)]
                left = (-1)**j*mp.fsum(v*mp.gammainc(beta+i,0,x) for i,v in coeff)
                right = (-1)**j*mp.fsum(v*mp.gammainc(beta+i,x,mp.inf) for i,v in coeff)
                # gammainc(beta+i,0,x) uses the analytic continuation at negative beta.
                assert left/mp.gamma(beta) > 0
                expected = (-1)**j*mp.sign(-u)**m if j>m else 1
                assert expected*right > 0
                ratio = (left+right)/mp.gamma(beta)
                actual = tau(m,j,True)/tau(m,j,False)
                assert abs(ratio-actual) < mp.mpf("1e-38")*max(1,abs(ratio))
                negative += int(actual<0)
                count += 1
    assert 0 < negative < count
    print("(42.4) moment vs Wronskian comparisons",count,"negative",negative)


def rational_example():
    x = Fraction(3, 2)
    a0 = sum(math.comb(3,i)*(-1)**i*x**(3-i)*math.factorial(i) for i in range(4))
    assert a0 == Fraction(-3,8)
    for j, exact in [(4,Fraction(843,176)), (6,Fraction(-2811,320))]:
        center = (x*x+2*x*j+j*(j+1))/(x+j)
        a1 = sum(math.comb(j-1,i)*(-1)**i*x**(j-1-i)*math.factorial(i)*(center-i-1)
                 for i in range(j))
        assert a1 == exact
    print("(42.9) rational sign tests: -3/8, 843/176, -2811/320")


def statistics():
    # Count the plateaus directly by partitions in z; integrate over u by midpoint rule.
    for T in [.65,1,1.3,2.7,2*math.pi/math.log(4),5.5,6.0]:
        n = math.floor(T)
        eta = T-n
        P = lambda t:(t*math.sqrt(1-t*t)+math.asin(t))/2
        gamma = P(eta)+P(1-eta)-math.pi/4
        steps = 10000
        out = [0.]*4
        band = [0.]*4
        for j in range(steps):
            u = (j+.5)/steps
            J = math.ceil(T-u)
            widths = [math.sqrt(1-(1-u)**2),math.sqrt(1-u*u)]
            L = [1-u-i-widths[i%2] for i in range(J+4)]
            for h in range(4):
                band[h] += 1-u+widths[0]-L[J+h]
            for d in range(1,5):
                levels = L[:J]
                endpoints = sorted(levels+[l+2*d for l in levels])
                for a,b in zip(endpoints,endpoints[1:]):
                    z = (a+b)/2
                    if sum(z-2*d < l < z for l in levels) == 2*d:
                        out[d-1] += b-a
        for h in range(4):
            assert abs(band[h]/steps-(T+h+math.pi/2+(-1)**(n+h)*gamma)) < .00013
            d = h+1
            A = T-2*d+1+(-1)**n*gamma if n >= 2*d-1 else 0
            assert abs(out[h]/steps-A) < .00013
        if n == 4:
            print("theta k=3/2 coefficients: g=0, pairs, triples",
                  *((round(a/(T*1.5),9)) for a in
                    [T+math.pi/2+gamma,T-1+gamma,T-3+gamma]))
    print("(43.1),(43.2) block areas checked, including T<1 and integer T")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    endpoints()
    contact()
    pascal()
    linear()
    rational_example()
    statistics()
    print("PASS. Finite checks only. No verification of uniform asymptotic estimates.")
