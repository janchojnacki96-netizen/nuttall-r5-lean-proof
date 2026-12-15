"""Finite audit of the two-index path, circle and change of scale. No -O."""
from functools import lru_cache
from math import comb
import sympy as sp
from flint import arb, ctx, fmpq as Q, fmpq_poly as Poly

if not __debug__:
    raise SystemExit("Run Python without -O")

x, z = sp.symbols("x z")


@lru_cache(None)
def moment(i):
    # S(t)=(2-t)^12/12! on [0,2], zero beyond 2. Scales are natural.
    return sp.Integer(2)**(i+12)/sp.factorial(i+12) if i>=-12 else sp.S.Zero


@lru_cache(None)
def quadrature(j,m):
    gram = sp.Matrix(j,j,lambda a,b:moment(m-a-b))
    col = sp.Matrix([moment(m-j-a) for a in range(j)])
    coeff = -(gram.inv()*col)
    J = sp.zeros(j)
    for i in range(1,j):
        J[i,i-1]=1
    J[:,j-1] = -coeff
    chi = sp.Poly((sp.eye(j)-z*J).det(method="domain-ge"),z)
    assert chi.nth(0)==1
    weights = sp.Matrix([[moment(m-i) for i in range(j)]])
    v = sp.eye(j)[:,0]
    jets = []
    for i in range(2*j+32):
        jets.append((weights*v)[0])
        v = J*v
    assert all(jets[i]==moment(m-i) for i in range(2*j))
    error = moment(m-2*j)-jets[2*j]
    assert (-1)**j*error>0
    return chi,error,jets[m:]


def edge(j,m,J,M):
    chi,e,u = quadrature(j,m)
    chi2,e2,v = quadrature(J,M)
    if J==j:
        assert M==m+1
        power, coeff = 2*j-M, -e2
    elif M==m:
        assert J==j+1
        power, coeff = 2*j-m, e
    else:
        assert m==2*j and J==j+1 and M==2*J
        power, coeff = 0, e-e2
    assert power>=0
    product = chi*chi2
    # Multiply the difference of the signed jets by both denominators.
    for i in range(31):
        a = sum(product.nth(t)*(v[i-t]-u[i-t])
                for t in range(min(i,product.degree())+1))
        assert a==(coeff if i==power else 0)
    # Verify the p^(-1) coefficient on the circle using the reciprocal
    # polynomial at -1/p and *ordinary* derivative data of exp(pt).
    inv=[sp.S.One]
    for i in range(1,31):
        inv.append(-sum((-1)**t*product.nth(t)*inv[i-t]
                        for t in range(1,min(i,product.degree())+1)))
    for i in range(31):
        observed=(-1)**i*(v[i]-u[i])
        expected=(-1)**power*coeff*inv[i-power] if i>=power else 0
        assert observed==expected


def transitions():
    counts = [0,0,0]
    for j in range(2,11):
        for l in range(0,min(7,j)+1):
            m=2*j-l
            edge(j,m,j+1,m)
            counts[0]+=1
            if l:
                edge(j,m,j,m+1)
                counts[1]+=1
        edge(j,2*j,j+1,2*j+2)
        counts[2]+=1
    print("Exact edges (degree, level, diagonal):", *counts)
    print("Signed jets and inverse-circle coefficients through order 30 OK")


def geometry():
    t,c,N,y,S = sp.symbols("t c N y S",positive=True)
    # t=|p|^2, P=Re p, Q0=|2c-p|^2, y=xi^2/4, N=nu
    P=c-t/N
    Q0=t+4*c*c-4*c*P
    G=1+4*c/N
    assert sp.factor(Q0-t*G)==0
    assert sp.factor((2*c-P)/Q0-(c/t+1/N)/G)==0
    logmain = -S*P/t-y*(2*c-P)/Q0
    assert sp.factor(logmain-((S-y/G)/N-c*(S+y/G)/t))==0
    # Exact separation of losses in degree and frequency.
    u,d = sp.symbols("u d",positive=True)
    freq = 2*sp.sqrt(2)*N + d
    loss = (freq**2/4-2*u**2)/N
    assert sp.simplify(loss-(2*(N-u)*(1+u/N)+sp.sqrt(2)*d+d*d/(4*N)))==0
    # Independent first-order expansion of the scale conversion.
    t,l,b0,Z,Zp = sp.symbols("t l b0 Z Zp")
    B = 1-t*(l-b0)
    adjusted = (Z+Zp*sp.log(B))/B
    assert sp.factor(adjusted.diff(t).subs(t,0)-(l-b0)*(Z-Zp))==0
    # Check that the O(a^-2) loss in §3 can be paid by a fixed larger D.
    p,s,D,F = sp.symbols("p s D F")
    slope=1+t*(p/(2*(1-s))-F/2)+D*t*t
    ratio=(1+t*p)*(1-s)/(1-(1+t*p)*s)*(1-t*F)/slope**2
    assert sp.simplify(ratio.diff(t).subs(t,0))==0
    assert sp.simplify(ratio.diff(t,2).subs(t,0).diff(D))==-4
    print("Circle, separation of exponents, scaling and radius correction OK")


def paths():
    # The test below needs only the algebraic premises on the path,
    # and exercises the floors for rationally spaced model frequencies.
    pairs = moves = 0
    for N in range(10,151):
        for a,b in [(1,3),(1,5),(2,7),(1,9),(3,11),(2,13)]:
            v=Q(a,b)
            def h(j):
                return 2*((j*a)//(2*b))
            for j in range(2,N):
                delta=h(j+1)-h(j)
                assert delta in (0,2)
                if delta==0 and h(j)>0:
                    levels = [h(j)-1,h(j)-2,h(j)-2]
                else:
                    levels = [h(j)]
                for l in levels:
                    assert 0<=l<=h(N)
                    assert h(N)-l<=(N-j)*v+4
                    moves+=1
                pairs+=1
    print("Rounding control on model paths (pairs, edges):",pairs,moves)


def scale():
    ctx.prec=448
    a = arb.pi()/arb(8).sqrt()
    d = a-1
    theta=(1/a).acos()
    uc=(a*a-1).sqrt()
    print("Predicted limit for the saving =", (4*d).str(28))
    # Bound z by repeated interval inclusion. This is a check of the
    # exact saddle model only. There are no determinant data here.
    def root(X):
        v=arb(0,1)/10
        assert X>5 and d/X<arb("0.1")
        for _ in range(180):
            v=((a*a+v*v).sqrt()-1-v*(v/a).asinh())/X
        assert v>0
        assert ((a*a+v*v).sqrt()-1-v*(v/a).asinh()-X*v).contains(0)
        return v
    for j in [3,6,12,24,48,96]:
        R=arb(10)**j
        L=R.log()
        X=L-a.log()
        # r=exp(R) is a real parameter for the conversion, not rounded.
        # 0<1/r<=exp(-1000) is more than sufficient at this precision.
        inv=arb(0,"1e-420")
        B=arb("0.75","0.25")*R
        right=R+(4/arb.pi()).log()+(1-inv).log()
        assert R/2+(R/2).log()<right<R+R.log()
        for _ in range(80):
            B=right-B.log()
        assert (B+B.log()-right).contains(0)
        scaled=4*R*((1-inv)*(R/B)*root((B/a).log())-root(X))
        assert 0<scaled-4*d<1/L
        print("log r=1e"+str(j),"model correction",scaled.str(16))
    # A finite check of the exact probability normalization used in §23.
    assert abs((a*a-uc*uc).sqrt()-1+uc*(uc/a).asin()-uc*theta)<arb("1e-100")
    assert abs(uc*(uc/a).asin()/(2*uc*theta)-arb("0.5"))<arb("1e-100")
    assert uc/(4*theta)>0


def series():
    # Use B(y0*u)/y0 in the normalization of stage 72 §24, with positive
    # Taylor coefficients. Check the coefficient estimate on 65 terms.
    a=arb.pi()/arb(8).sqrt()
    theta=(1/a).acos()
    uc=(a*a-1).sqrt()
    var=uc/(4*theta)
    q=(a-1)/a
    P=Poly([0]+[Q(comb(2*j-2,j-1),4**(j-1)*2*j*(2*j-1)) for j in range(1,65)])
    power=[Poly([1])]
    for _ in range(64):
        power.append((power[-1]*P).truncate(65))
    coeff=[]
    for j in range(65):
        m=2*j+1
        c=a*sum(arb(comb(m,k))*q**(m-k)*arb(power[k][j]) for k in range(j+1))/m
        assert 0<c<uc*theta**m/m
        coeff.append(c)
        estimate=uc*theta**m/(m*(2*arb.pi()*var*m).sqrt())
        if j in (8,16,32,64):
            print("Absolute coefficient / local limit at j="+str(j), (c/estimate).str(14))
    for j in range(64):
        assert coeff[j+1]<theta**2*coeff[j]
    print("All checks passed; the analytic input remains conditional.")


if __name__=="__main__":
    transitions()
    paths()
    geometry()
    scale()
    series()
