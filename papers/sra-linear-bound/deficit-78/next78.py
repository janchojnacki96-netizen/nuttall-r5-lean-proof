"""Finite audit for stage 78. Python 3, SymPy and python-flint required.

The exact polynomial checks concern local expansions and the conversion
between the two scales. The numeric balls below are conditional only on
the displayed integral definitions and coefficient majorant in the text.
No finite computation proves the analytic comparison with m(r).
"""
from flint import fmpq as Q, fmpq_poly as P, arb, ctx
import sympy as sp

if not __debug__:
    raise SystemExit("Run Python without -O")


def saddle():
    x, b, alpha, e = sp.symbols("x b alpha e")
    q1 = (alpha-b)*x
    q2 = (alpha-b)*q1 + (alpha*b-b*b+alpha**2)*x**2/2
    q = x+e*q1+e**2*q2
    # S=e^(-x) V, differentiate using db/dx=-b
    S = sp.expand(1-e*b*q+alpha*e**2*b*q*q/2)
    exact = (1-alpha*e*q)*(1+e*q1+e**2*(q2+q1**2/2))
    check = sp.expand(exact-S)
    assert all(check.coeff(e,i)==0 for i in range(3))
    def cubic(y):
        a,b,c = (y.expand().coeff(e,i) for i in (1,2,3))
        return c-a*b+a**3/3
    L = cubic(S+S.diff(x)-b*S.diff(b))-2*cubic(S)
    initial = [
        -x**2+3*x-1, -x**3+13*x**2/2-8*x+1,
        2*x**3/3-4*x**2+4*x-sp.Rational(1,3)]
    assert sp.expand(L-sum(alpha**(3-j)*b**j*value
                           for j,value in enumerate(initial,1)))==0
    print("Saddle and all third-order Toda initial polynomials: exact")
    return [P([Q(str(poly.coeff(x,k))) for k in range(4)]) for poly in initial]


def traces():
    # Integrate each u^j log(u)^k from 1/2 to 1 by parameter differentiation.
    u, l, w = sp.symbols("u l w")
    h = 1-u
    L = sp.log(2)
    def integral(expr):
        result = 0
        for term in sp.expand(expr).as_ordered_terms():
            coef,j,k = term.as_coeff_exponent(u)[0], term.as_powers_dict()[u], term.as_powers_dict()[l]
            coef = sp.cancel(coef/l**k)
            if j==-1:
                result -= coef*(-L)**(k+1)/(k+1)
            else:
                result += coef*sp.diff((1-sp.exp(-L*w))/w, w,k).subs(w,j+1)
        return sp.expand(result)
    D, B = 1-2*h, h*u
    beta, Gamma = (1/u-1-2*l), 2*h-D*l
    Y = -1/(2*u*u)-2/u+3+4*l+l*l-l/u
    WZ = -(sp.pi**2/12-L*L/2)/4 + integral((3*h-2)*l)
    g2 = 4*integral((u-sp.Rational(1,2))*((beta-3)/2-2*Y))-2*WZ
    assert (g2+sp.Rational(7,8)-L/4-3*L*L/4-sp.pi**2/24).expand()==0
    assert integral(D*D-2*B)==0
    assert integral(2*D*Gamma-2*B*(beta-1))==sp.Rational(1,6)
    assert integral(D**3-6*B*D)==-sp.Rational(1,16)
    print("Weighted g2 integral after parts; T2 and T3 continuum traces: exact")


def phase():
    e,y,p,g,g2 = sp.symbols("e y p g g2")
    x = y*e
    # At rho=0 and d'/m=1+p*e. Simplify 1/(1+p*e) through degree 2.
    tau = 1+p*e
    u = (x+x**3/24)*(1-p*e+p**2*e**2)
    I = -tau*(x*x/8+x**3/48)-(1+g*e+g2*e**2)*u/2-e*u**2/6+u**3/24
    cauchy = -tau*(x/2+x*x/24)
    B = x+x*x/6+g*x*e/2+e*x*x/6+g2*x*e*e/2
    residual = sp.expand(I+cauchy+B)
    assert [residual.coeff(e,k) for k in range(3)]==[0,0,0]
    assert residual.coeff(e,3).subs(p,0)==0
    n,n3,C,y0,eta = sp.symbols("n n3 C y0 eta")
    f = -C*e+(n+e*n3-e*eta/4)*e**2+B
    U = y*(1+f+f**2/2+f**3/6)
    W = -y-e*y*y/2-e**2*y**3/6-e**3*y**4/24
    t = y-C
    J = (y*y+y0*y0)/(2*y)-C
    F1 = n+g*y/2+t*t/2
    F2 = n3-eta/4+y*y/6+g2*y/2-y**3/24+t*(n+y*y/6+g*y/2)+t**3/6
    diff = sp.expand((U+W)/y+e*(y0**2/(2*y)-J-e*F1-e**2*F2))
    assert all(diff.coeff(e,k)==0 for k in range(4))
    # Derivative in y uses C'=-p/y. At the limit p=0, C=y=y0.
    slope = (F1.diff(y)-p/y*F1.diff(C)).subs({p:0,C:y0,y:y0})
    curvature = (J.diff(y,2)-p/y**2).subs({p:0,y:y0})
    assert sp.simplify(-slope**2/(2*curvature)+g*g*y0/8)==0
    print("Gamma rotation (p=0 at cubic order), contact, minimum shift: exact")


def scale():
    L, la, beta, d, z3, H0, c = sp.symbols("L lambda beta d z3 Hstar c")
    t = L-beta
    z = d/L+d*la/L**2+z3/L**3
    H = H0/L+(H0*la+c*d)/L**2
    expr = 4*L*((t*t-t)*z+(t-3*t*t/2)*z.diff(L)
                +t*t*z.diff(L,2)/2+4*t*H-2*t*H.diff(L))
    C77 = 4*d*(la+sp.Rational(1,2)-2*beta)+16*H0
    C0 = 4*(z3+2*d*la*(1-beta)+d*beta*(beta-2)+4*(H0*la+c*d)+(2-4*beta)*H0)
    rem = (expr-4*d*L*L-C77*L-C0).expand()
    assert all(rem.coeff(L,k)==0 for k in range(3))
    print("Conversion through constant order in R^2 D_r: exact")


def norm(initial, n=360):
    # All coefficients are rational polynomials in x. Keep h^0 ... h^(n-1).
    x = P([0,1])
    ell = [Q(0)]+[Q(-1,k) for k in range(1,n+1)]
    F,T,V = [],[],[]
    cumulative = Q(0)
    for k in range(n):
        z = int(k==0)
        B = 1-z-2*ell[k]
        cumulative += ell[k]
        Y = (-Q(k+1,2)-2+3*z+4*ell[k]
             +sum(ell[j]*ell[k-j] for j in range(k+1))-cumulative)
        Z = ell[k+1]-4*ell[k]+(2*ell[k]**2 if k else 0)
        F.append(z*(2*x-1)+B)
        T.append(z*(x*x-3*x)+B*x+Y)
        V.append(z*(-x*x+3*x)-B*x+Z)
    def product(a,b):
        return [sum((a[i]*b[k-i] for i in range(k+1)),P()) for k in range(n)]
    ff = product(F,F)
    M3 = [p+r*Q(1,6) for p,r in zip(product(F,T),product(ff,F))]
    M2 = product(F,V)
    M1 = [P()]*n
    N3 = Q(0)
    for j,M in enumerate([M1,M2,M3],1):
        p = initial[j-1]
        total = Q(0)
        for k in range(n):
            total += p[0]*Q(1,2**(k+1)*(k+1))
            if k+1<n:
                dp = p.derivative()
                D = dp.derivative()-(2*j+1)*dp+j*(j+1)*p
                p = p-D*Q(1,(k+1)*(k+2))+M[k]-M[k+1]
                assert p.degree()<=3
        N3 += total*Q(1,2**(3-j))
    # Weighted polynomial norm <=2*10^20 at delta=3/4 in each row.
    # Integration from 0 to 1/2 yields a geometric tail with ratio 2/3.
    assert 1220*arb(39).exp()<2*10**20
    error = 3*10**21*(arb(2)/3)**n/(n+1)
    print("Terms per row:",n,"  tail at most",error.str(5))
    return arb(N3)+arb(0,error)


def values(N3):
    log2 = arb(2).log()
    g = arb('0.5')+log2
    y0 = arb.pi()/arb(8).sqrt()
    g2 = -arb(7)/8+log2/4+3*log2**2/4+arb.pi()**2/24
    H2 = N3+y0*(g2/2-g*g/8)+y0*y0/6-y0**3/24
    la = y0.log()
    beta = (4/arb.pi()).log()
    d = y0-1
    c = 1+log2-g/2-y0
    H = (1-3*log2)/2+y0*g/2
    z3 = d*la*la-d*d/(2*y0)
    C0 = 4*(z3+2*d*la*(1-beta)+d*beta*(beta-2)+4*(H*la+c*d)+(2-4*beta)*H)
    for name,value in [('N3',N3),('g2',g2),('H2',H2),('C0',C0),('C0+16H2',C0+16*H2)]:
        print(name,value.str(37))
    assert H2>arb('0.06781947052632') and H2<arb('0.06781947052633')
    assert C0+16*H2>arb('1.63998959864539') and C0+16*H2<arb('1.63998959864540')


if __name__=="__main__":
    ctx.prec = 320
    initial = saddle()
    traces()
    phase()
    scale()
    values(norm(initial))
