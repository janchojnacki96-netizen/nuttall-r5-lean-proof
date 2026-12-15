"""Continuum Toda phase, p=0. SymPy + python-flint. No claim on m(r)."""
from flint import fmpq as Q, fmpq_poly as P, arb, ctx
from math import comb, factorial
import sympy as sp

if not __debug__:
    raise SystemExit("Use Python without -O")
ctx.prec = 360
DEG = 6
N = 610
c = Q(3,4)
h = P([0,1])


def initial(order):
    """Taylor arithmetic in epsilon, polynomial coefficients in x and b=exp(-x)."""
    x,b = sp.symbols("x b")

    def mul(a,d):
        return [sp.expand(sum(a[i]*d[k-i] for i in range(k+1))) for k in range(order+1)]

    def log1p(u):
        assert u[0]==0
        v = [sp.Integer(0)]*(order+1)
        for k in range(1,order+1):
            v[k] = sp.expand(u[k]-sum((i*v[i]*u[k-i] for i in range(1,k)),sp.Integer(0))/k)
        return v

    def phase(q):
        z = [sp.Integer(0)]+q[:order]                 # epsilon*q
        s = [b*sp.expand(-a+d/4) for a,d in zip(z,mul(z,z))]
        return s,log1p(s),log1p([-a/2 for a in z])

    q = [x]+[sp.Integer(0)]*order
    for _ in range(order):
        _,L,G = phase(q)
        q = [x]+[sp.expand(L[k]-G[k]) for k in range(1,order+1)]
    s,L,G = phase(q)
    assert all(sp.expand(q[k]-L[k]+G[k])==0 for k in range(1,order+1))
    dL = log1p([sp.expand(v+v.diff(x)-b*v.diff(b)) for v in s])
    init = {}
    for r in range(1,order+1):
        w = sp.expand(dL[r]-2*L[r])
        assert w.coeff(b,0)==0 and sp.degree(w,b)<=r and sp.degree(w,x)<=r
        for j in range(1,r+1):
            init[r,j] = P([Q(str(w.coeff(b,j).coeff(x,i))) for i in range(r+1)])
    return init


def weighted_majorant(r):
    """Upper bound on product of the recurrence multipliers."""
    C = 4*r*r+r
    stop = C
    partial = Q(1)
    for i in range(1,stop+1):
        partial *= 1+Q(C,i*(i+1))
    return 3*partial  # remaining product <= exp(C/(stop+1)) < 3


def integrate_ball(p,M):
    """For a polynomial prefix of length N, given a full weighted l1 bound M."""
    radius = M*Q(2,3)**N/(2*(N+1))
    return arb(p.truncate(N).integral()(Q(1,2)))+arb(0,arb(radius))


def toda(order):
    init = initial(order)
    L,E = {},{}
    norms,expnorms = [Q(0)],[Q(1)]
    values = [P()]
    derivs = [P()]
    expvals = [P([1])]
    for r in range(1,order+1):
        m_bound = sum(Q(i,r)*norms[i]*expnorms[r-i] for i in range(1,r))
        L0 = sum(abs(init[r,j][i]) for j in range(1,r+1) for i in range(r+1))
        norms.append((L0+2*m_bound)*weighted_majorant(r)/(1-c))
        expnorms.append(norms[-1]+m_bound)
        for j in range(1,r+1):
            # M contains the non-linear part of the exponential.
            M = [P() for _ in range(r+1)]  # x-polynomial, h-series coefficients
            for i in range(1,r):
                for f in range(1,i+1):
                    if not 1<=j-f<=r-i:
                        continue
                    for l,p in enumerate(L[i,f]):
                        for t,q in enumerate(E[r-i,j-f]):
                            M[l+t] += (p*q).truncate(N)*Q(i,r)
            prev = init[r,j]
            rows = [prev]
            for k in range(N-1):
                dp = prev.derivative()
                op = dp.derivative()-(2*j+1)*dp+j*(j+1)*prev
                diff = P([p[k]-p[k+1] for p in M])
                prev = prev-Q(1,(k+1)*(k+2))*op+diff
                rows.append(prev)
            L[r,j] = [P([p[i] for p in rows]) for i in range(r+1)]
            E[r,j] = [p+q for p,q in zip(L[r,j],M)]
        values.append(sum(L[r,j][0] for j in range(1,r+1)))
        derivs.append(sum(L[r,j][1]-j*L[r,j][0] for j in range(1,r+1)))
        expvals.append(sum(E[r,j][0] for j in range(1,r+1)))
        print("Weighted bound L%d:"%r,arb(norms[r]).str(6))
    return values,derivs,expvals,norms,expnorms


def traces(order):
    vals,ds,ev,cn,en = toda(order)
    D = [1-2*h]+[p.integral().truncate(N) for p in ds[1:]]
    B = [(h*(1-h)*p).truncate(N) for p in ev]
    Dn = [1+2*c]+[2*i*c*cn[i] for i in range(1,order+1)]
    Bn = [c*(1+c)*t for t in en]
    norms = {r:integrate_ball(vals[r],cn[r]) for r in range(1,order+1)}
    print("Norm coefficients:", [norms[i].str(34) for i in range(1,order+1)])
    tr = {}
    one = ([P([1])]+[P()]*(order-1),[Q(1)]+[Q(0)]*(order-1))

    def mul(u,v):
        pols, bounds = u
        ops, mag = v
        return ([sum(pols[i]*ops[k-i] for i in range(k+1)).truncate(N) for k in range(order)],
                [sum(bounds[i]*mag[k-i] for i in range(k+1)) for k in range(order)])

    dd,bb = [one],[one]
    for j in range(1,order+1):
        dd.append(mul(dd[-1],(D,Dn)))
        bb.append(mul(bb[-1],(B,Bn)))
        row = [P() for _ in range(order-j+1)]
        bounds = [Q(0)]*(order-j+1)
        for l in range(j//2+1):
            coef = (-1)**l*comb(j,2*l)*comb(2*l,l)
            polys,mags = mul(dd[j-2*l],bb[l])
            for k in range(order-j+1):
                row[k] += coef*polys[k]
                bounds[k] += abs(coef)*mags[k]
        for k in range(order-j+1):
            tr[j,k] = integrate_ball(row[k],bounds[k])
        print("Trace %d:"%j,[tr[j,k].str(34) for k in range(order-j+1)])
    return norms,tr


def stationary(order):
    norms,tr = traces(order)
    log2 = arb(2).log()
    pi = arb.pi()
    b = pi/8
    t = b/arb(2).sqrt()
    g = log2+arb(1)/2
    g2 = -arb(7)/8+log2/4+3*log2**2/4+pi**2/24
    N2 = (1-3*log2)/2
    N3 = arb(11)/12+log2/4-5*log2**2/4-pi**2/24
    assert norms[1].contains(0) and norms[2].overlaps(N2) and norms[3].overlaps(N3)
    for key,expected in {(1,0):arb(1)/4,(1,1):g/4,(1,2):g2/4,(2,0):0,
                         (2,1):arb(1)/6,(3,0):-arb(1)/16,(4,0):0}.items():
        assert tr[key].overlaps(arb(expected))

    # Coefficients F_j^(d)(t0)/d! of the continuum phase, p=0.
    def F(j,d):
        s = (norms[j+1]-int(j==0)) if d==0 else arb(0)
        if j==0:
            s += (-1)**d*b*b/t**(d+1)
        for l in range(max(1,d),j+2):
            s += (arb(2)*4**l/l)*tr[l,j+1-l]*comb(l,d)*t**(l-d)
        return s

    # Find a formal series h with stationary point t+h.
    u = [arb(0) for i in range(order)]
    def coeff(n, derivative=False):
        result = arb(0)
        powers = [arb(1)]+[arb(0)]*n
        for d in range(n+1):
            for j in range(n-d+1):
                result += powers[n-j]*F(j,d+int(derivative))*(d+1 if derivative else 1)
            powers = [sum((u[i]*powers[k-i] for i in range(k+1)),arb(0)) for k in range(n+1)]
        return result
    assert F(0,1).contains(0) and F(0,2)>0
    for n in range(1,order):
        u[n] = -coeff(n,True)/(2*F(0,2))
        assert coeff(n,True).contains(0)
    H = [coeff(i) for i in range(order)]
    assert H[1].overlaps(N2+2*g*t)
    assert H[2].overlaps(N3+2*g2*t-g*g*t/2+arb(8)/3*(t*t-t**3))
    assert H[3].overlaps(F(3,0)-g*t*F(2,1)/2+g**3*t/4)
    print("Stationary point coefficients:",[z.str(32) for z in u[1:]])
    for i,z in enumerate(H):
        print("H%d"%i,z.str(36))
    print("Coefficients for the continuum phase at p=0 only.")

if __name__=="__main__":
    stationary(DEG)
