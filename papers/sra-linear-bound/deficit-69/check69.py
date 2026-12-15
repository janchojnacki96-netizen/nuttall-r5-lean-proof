"""Exact identities and finite index checks for stage 69."""
import sympy as S
from flint import arb,ctx
from math import comb

if not __debug__:
    raise SystemExit("Run without -O")


def identities():
    x,y,a,s,h,L,delta,B,k,eta,b = S.symbols(
        'x y a s h L delta B k eta b',positive=True)
    I=S.I
    f=x/(1-x)-2*S.log(1-x)
    F=2*x-(1-2*x)*S.log(1-x)
    assert S.integrate(f-1,(x,0,S.S.Half))==0
    assert S.simplify(F.diff(x)-(3-f))==0
    assert S.simplify(F.subs(x,S.S.Half)-1)==0
    # First-order transfer of the saddle data: h = 1/alpha_*.
    # B is a placeholder for beta(s), y for the local coordinate.
    slope=-S.exp(y)+h*(S.exp(y)/2-1)
    factor=(1+h*B*S.exp(-y))/slope**2
    jet=(factor.diff(y)/(factor*slope)).subs(y,0)
    assert S.series(factor.subs(y,0),h,0,2).removeO().expand()==(1+h*(B-1)).expand()
    assert S.series(jet,h,0,2).removeO().expand()==(2+h*(B-3)).expand()
    # Second derivative of the transformed theta summand.
    g=delta**(-S.S.Half)*S.exp(-B/delta)
    assert S.simplify(g.diff(delta,2)/g*delta**4-(B**2-3*B*delta+3*delta**2/4))==0
    assert S.simplify(g.diff(delta)/g*delta**4-(B*delta**2-delta**3/2))==0
    # h = 1/sqrt(nu), upper boundary approached at b-h^2.
    z=s*h-I*h**2
    D=I*(S.exp(4*z)-1)
    estimate=-I/(4*s*h)+1/(4*s**2)+I/2
    assert S.simplify(S.series(1/D-estimate,h,0,1).removeO())==0
    phase=B/(4*s)-2*eta*b*s
    assert S.simplify(-phase.diff(s)-(B/(4*s**2)+2*eta*b))==0
    # Density, including both branches in s and both equal half-integer modes.
    t=S.sqrt(B/(4*k))
    amp2=4*B**4*(4*s)**(-9)*S.exp(-2*eta*s**2-B/(2*s**2))
    density=-2*t.diff(k)*amp2.subs(s,t)
    assert S.simplify(density-k**3*S.exp(-2*k-eta*B/(2*k))/256)==0
    mod2=(2*a-(x-I*y)**2/a)*(2*a-(x+I*y)**2/a)
    assert S.simplify(mod2.subs(a,S.sqrt((x*x+y*y)/2))-8*y*y)==0
    # Exact triangular domain. Since signs give F_j and F_(j+1) jointly,
    # its cells are indexed by j and L. The first coordinate is the degree.
    print("Central correction, theta derivatives, cusp, frequency, density and contour OK")


def geometry():
    cases=cells=inner=outside=0
    for n in range(3,56):
        for h in range(1,n//3+1):
            M=2*n
            def valid(j,L):
                return 0<=j<=n and M-2*h<=L<=M and L-j>=n-h
            cases+=1
            for L in range(M-2*h,M+1):
                for j in range(min(n,L-n+h)+1):
                    assert valid(j,L)
                    cells+=1
                    if 2*j>L:
                        assert valid(j-1,L-1) and valid(j-1,L)
                        assert valid(L-j,2*(L-j))
                    # Here h in the loop is the outer width H in the text.
                    if 2*j>L and L-j>=n-(h-1) and L>=M-2*(h-1):
                        assert valid(j,L-1)
                        inner += 1
                        if L-1-j<n-(h-1) or L-1<M-2*(h-1):
                            outside += 1
                    if L<M:
                        assert valid(j,L+1)
                    if L>M-h and j:
                        assert valid(j,L-1) and valid(j-1,L-1)
                    k=n-j
                    assert 2*(j+1)-L<=h+2-k
                    if k>=h:
                        assert 2*(j+1)-L<=2
                    else:
                        assert M-L<=h+k
    assert 0<outside<inner
    print(f"Extra level: {inner} checks, {outside} would leave the smaller triangle")
    print(f"Triangle: {cases} pairs (n,h), {cells} cells OK")


def recurrence():
    """Independent finite Hankel calculation at a point with a_l = 1/l!.
    This tests the algebra only. The model is not theta."""
    from functools import lru_cache

    X=S.Symbol('X')
    w=S.Rational(7,3)
    def a(l):
        return 1/S.factorial(l) if l>=0 else S.S.Zero

    @lru_cache(None)
    def base(j,L):
        # Moment equations for a monic polynomial, no recurrence used.
        def moment(i):
            return w**(L-i)*a(L-i)
        if not j:
            return S.S.One,moment(0)
        G=S.Matrix(j,j,lambda i,k:moment(int(i+k)))
        c=G.inv()*S.Matrix([-moment(i+j) for i in range(j)])
        Q=X**j+sum(c[i]*X**i for i in range(j))
        P=(-1)**j*(moment(2*j)+sum(c[i]*moment(i+j) for i in range(j)))
        assert P>0 if j<=L else (j==L+1 and P==0)
        assert (-1)**j*Q.subs(X,-1)>0
        return Q,P

    checks=boundary=0
    for L in range(3,14):
        for j in range(1,min(7,L)+1):
            Q,P=base(j,L)
            old,past=base(j,L-1)
            if L==j:
                assert past==0  # auxiliary boundary case, not used as a divisor
                boundary+=1
            lower,B=base(j-1,L)
            prev,A=base(j-1,L-1)
            assert S.expand(Q-X*prev+A/B*lower)==0
            assert S.expand(Q-old+P/A*prev)==0
            checks+=int(L>j)
    print(f"Two level changes for {checks} exact Hankel pairs and {boundary} degenerate cases OK")

    # Represent X modulo the unscaled polynomial, using the power basis.
    for n in range(1,7):
        M=2*n
        Q,P=base(n,M)
        monic=S.Poly(w**n*Q.subs(X,X/w),X)
        p=(monic**2).all_coeffs()
        assert len(p)==M+1 and p[0]==1
        J=S.zeros(n)
        for i in range(1,n):
            J[i,i-1]=1
        for i in range(n):
            J[i,n-1]=-monic.nth(i)
        assert J.charpoly(X).all_coeffs()==monic.all_coeffs()
        row=S.Matrix([[a(M-i) for i in range(n)]])
        v=S.eye(n)[:,0]
        T=[]
        for j in range(M+19):
            T.append((row*v)[0])
            v=J*v
        assert T[:M]==[a(M-i) for i in range(M)]
        assert a(0)-T[M]==(-1)**n*P
        for j in range(19):
            g=sum(p[l]*a(l-j) for l in range(M+1))
            rhs=sum(p[l]*(a(l-j)-T[M+j-l]) for l in range(min(j,M)+1))
            assert g==rhs
    print("Reversed polynomial, Gaussian quadrature, identity (11) up to order 18 OK")



def inverse():
    # Negative primitive V. Signed derivatives at zero form an ordinary series.
    p=[1,-4,9,-14,12,-6,1]
    b=[1]
    for i in range(1,36):
        b.append(-sum(p[j]*b[i-j] for j in range(1,min(i,len(p)-1)+1)))
    f=[(-1)**j*(j*j+7) for j in range(len(b))]
    g=[sum(b[j]*f[i-j] for j in range(i+1)) for i in range(len(b))]
    for m in range(1,len(b)):
        assert sum(p[j]*g[m-j] for j in range(min(m,len(p)-1)+1))==f[m]
        # d/dt of sum b_j (-t)^j/j! convolved with f, in signed jets.
        val=f[m]
        for j in range(1,m+1):
            u=m-j
            beta=sum(S.Rational((-1)**k*comb(j-1,k),k+u+1)
                     for k in range(j))
            val+=b[j]*f[u]*beta*j*comb(m,j)
        assert val==g[m]
    print("Inverse Volterra convolution to order 35 OK")


def constants():
    ctx.prec=180
    d=arb.pi()/arb(2).sqrt()/2-1
    assert 4*d>arb("0.44288293815") and 4*d<arb("0.44288293816")
    print("4d =", (4*d).str(28))
    print("Checks passed. They do not prove the uniform analytic inputs.")


if __name__=="__main__":
    identities()
    geometry()
    recurrence()
    inverse()
    constants()
