"""Interval algorithm for c[n,j]=[v^n u^j] D(u,v) at arbitrary indices.

Usage: python all84.py [n j [bits]]. Requires python-flint.
The default run covers 0 <= n,j <= 5. All power series use finite truncation.
The output concerns the continuous model, conditional on its analytic derivation.
"""
from math import factorial
from sys import argv
from flint import arb, arb_series as S, fmpq as F, fmpq_poly as Poly, ctx

if not __debug__:
    raise SystemExit("Run without -O")


def lagrange(k):
    """Exact Lagrange polynomials at 0,...,k."""
    x = Poly([0,1])
    basis = []
    for i in range(k+1):
        p = Poly([1])
        for j in range(k+1):
            if j!=i:
                p *= (x-j)*F(1,i-j)
        basis.append(p)
    return basis


def local_polynomials(k):
    """Q=L-log(1-t Q/2), U=Q-t Q**2/4, L=-log(zeta)."""
    Q = [Poly([0,1])]
    U = Q.copy()
    for n in range(1,k+1):
        sq = sum((Q[i]*Q[n-1-i] for i in range(n)), Poly())
        Q.append(Q[-1]*F(1,2)+sq*F(n-1,4*n))
        U.append(Q[-1]-sq*F(1,4))
    return Q,U


def legendre(k):
    """Table [w^l X^i] P_(m+w)(X) with w a dummy variable."""
    w = S([0,1])
    logA = [0,-arb(2).log()]
    for i in range(2,k+1):
        logA.append(arb(i).zeta()*F(1-(-1)**i-2**i,i*2**i))
    A = S(logA).exp()
    minus = S([(-1)**i*A[i] for i in range(k+1)])
    a = [A,-w*minus/(1+w)]
    for m in range(1,k+1):
        a.append(-(w+m)*a[m-1]/(w+m+1))
    result = []
    for m in range(k+2):
        z = w+m
        row = [a[m],z*(a[m-1] if m else minus)]
        for i in range(k-1):
            row.append(row[i]*(i-z)*(i+1+z)/((i+1)*(i+2)))
        result.append([[q[l] for q in row] for l in range(k+1)])
    return result


def powers(x,n):
    v = [S([1])]
    for _ in range(n):
        v.append(v[-1]*x)
    return v


def moments(table,m,r,X,k):
    """M[l]=<zeta^m (-log zeta)^l>. Each entry is a series in t."""
    basis = []
    for coeff in table[m]:
        c = S([0])
        for y in reversed(coeff):
            c = c*X + y
        basis.append(c)
    er = (m*r).exp()
    re = [a/factorial(i) for i,a in enumerate(powers(r,k))]
    return [(-1)**l*factorial(l)*er*
            sum((basis[l-i]*re[i] for i in range(l+1)), S([0]))
            for l in range(k+1)]


def average(M, poly, t):
    z = S([0])
    for p in reversed(poly):
        z = t*z + sum((M[i]*arb(p[i]) for i in range(len(p))), S([0]))
    return z


def ray(a,j,table,polys):
    """Qmin(epsilon,p) on epsilon=t, p=a*t, retaining [t^0]..[t^j]."""
    t = S([0,1])
    p = a*t
    k = j+1
    Q,U = polys
    r,X = S([0]),S([0])
    for _ in range(k):
        M0 = moments(table,0,r,X,k)
        M1 = moments(table,1,r,X,k)
        r,X = -(1-t*average(M0,U,t)).log(),t*(-r).exp()*(average(M1,U,t)-p)
    D = r.exp()*X
    rad2 = (2*r).exp()
    B = rad2*(1-X*X)/4
    M = [moments(table,i,r,X,k) for i in range(j+3)]
    A = [S([0]),1+t*p]
    for i in range(2,j+3):
        A.append(M[i-1][0]-M[i][0]+t*average(M[i],U,t))
    h = (1+t*p)/2
    N = -t*p+h*B.log()-r-((1+X)/2).log()-t*(D-t*average(M[1],Q,t)/2)
    assert N[0].contains(0) and N.prec>=j+2
    N_over_t = S([N[i+1] for i in range(j+1)])
    # G(z)/z = sqrt(1-2D/z+exp(2r)/z^2).
    G = [S([1]),-D]
    for i in range(2,j+2):
        G.append(((rad2 if i==2 else S([0]))-
                  sum((G[q]*G[i-q] for q in range(1,i)),S([0])))/2)
    T = [None]
    for i in range(1,j+2):
        T.append(sum((G[q]*A[i+1-q] for q in range(i+1)),S([0]))/2)
    y = arb.pi()/arb(8).sqrt()
    rho = S([y])
    for _ in range(j+1):
        Z = powers(t*rho,j)
        slope = p/rho-y*y/(2*rho*rho)+2*sum(T[i+1]*Z[i] for i in range(j+1))
        rho = rho-y*slope
    Z = powers(t*rho,j)
    out = (N_over_t+p*rho.log()+y*y/(2*rho)+
           2*rho*sum(T[i+1]*Z[i]/(i+1) for i in range(j+1)))
    assert out.prec>=j+1
    return out


def local(j):
    ctx.cap = j+2
    table = legendre(j+1)
    polys = local_polynomials(j)
    data = [ray(a,j,table,polys) for a in range(j+1)]
    lags = lagrange(j)
    # Coefficients indexed by (power of epsilon, power of p).
    q = {}
    for k in range(j+1):
        for i in range(j+1):
            value = sum(data[a][k]*arb(lags[a][i]) for a in range(j+1))
            if i<=k:
                q[k-i,i] = value
            else:
                assert value.contains(0)
    return q


def physical_ray(a,m,j,q):
    """v=t, u=a*t. Terms omitted from Qmin are multiples of u^(j+1)."""
    t = S([0,1])
    u,v = a*t,t
    beta = (4/arb.pi()).log()
    s,F0 = 1-v,S([q[0,0]])
    for _ in range(m):
        p = u*F0
        E = powers(2*u*v/s,j)
        P = powers(p,j)
        qval = sum(E[i]*P[l]*w for (i,l),w in q.items())
        s,F0 = 1-v+u*v*(beta-(s+2*u*v*p).log()),qval/(1+u*(s/2).log())
    result = 4*F0/(s+2*u*u*v*F0)
    assert result.prec>=m+1
    return result


def coefficients(n,j,bits=None):
    if min(n,j)<0:
        raise ValueError("Indices must be nonnegative")
    m = n+j
    ctx.prec = bits or 240+12*m
    q = local(j)
    ctx.cap = max(2,m+1)
    rows = [physical_ray(a,m,j,q) for a in range(m+1)]
    lags = lagrange(m)
    return {(i,l):sum(rows[a][i+l]*arb(lags[a][l]) for a in range(m+1))
            for i in range(n+1) for l in range(j+1)}


def main(n,j,bits=None):
    c = coefficients(n,j,bits)
    q = local(j)
    print("Indices n <= %d, j <= %d, Arb precision %d bits" % (n,j,ctx.prec))
    b = arb(2).log()
    y = arb.pi()/arb(8).sqrt()
    beta = (4/arb.pi()).log()
    d = y-1
    H = (1-3*b)/2+y*(arb(1)/2+b)/2
    harmonic = arb(0)
    for i in range(n+1):
        if i:
            harmonic += arb(1)/i
        assert (c[i,0]-4*d).contains(0)
        if j>=1:
            target = 4*d*(y.log()+(1-i)*harmonic+i-i*beta)+8*i*H
            assert (c[i,1]-target).contains(0)
    print("Leading and available first derivative columns OK")
    # Independent balls obtained earlier by truncating the Toda series in h.
    check = {3:("0.00493321598606859507831773005879165678","4e-39"),
             4:("-0.0153889600429384484142187263815596659","2e-38"),
             5:("-0.00284969245190869499925030333337634064","3e-40")}
    for k,(mid,err) in check.items():
        if k<=j:
            assert (q[k,0]-arb(mid,err)).contains(0)
            print("Overlap with series81.py at H%d OK" % k)
    old = {(2,2):"1.639989598645394693560202486058",
           (2,3):"-1.116611026159019420052793555760",
           (3,2):"2.399970853417826318666760382141",
           (3,3):"-2.435976186234372463896498574572"}
    for key,val in old.items():
        if key in c:
            assert (c[key]-arb(val,"1e-29")).contains(0)
            print("Overlap with physical83.py at",key,"OK")
    for i in range(min(n,j)+1):
        print("c[%d,%d] =" % (i,i),c[i,i].str(38))
    if n!=j:
        print("c[%d,%d] =" % (n,j),c[n,j].str(38))
    if any(c[key].rad()>=arb("1e-32") for key in c):
        print("Some intervals are wide. Increase the optional bit precision.")


if __name__=="__main__":
    if len(argv)==1:
        main(5,5)
    elif len(argv) in (3,4):
        main(*map(int,argv[1:]))
    else:
        raise SystemExit("Usage: python all84.py [n j [bits]]")
