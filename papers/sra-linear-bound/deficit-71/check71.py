"""Exact controls for the shifted reconstruction, triangle and spectral averaging."""
import sympy as S
from flint import arb, ctx

if not __debug__:
    raise SystemExit("Use Python without -O")


def triangle():
    pairs=cells=outer=0
    # m0=2n-h0, width s, larger width s+1
    for n in range(6,47):
        for h0 in range(2,n//2+1,2):
            for s in range(1,n//4):
                if n-h0-s-1<0:
                    continue
                m0=2*n-h0
                def inside(j,m,width):
                    return (0<=j<=n and m0-2*width<=m<=m0
                            and m-j>=n-h0-width)
                H=s+1
                pairs+=1
                for m in range(m0-2*H,m0+1):
                    for j in range(min(n,m-n+h0+H)+1):
                        assert inside(j,m,H)
                        cells+=1
                        if m<m0:
                            assert inside(j,m+1,H)
                            if j:
                                assert inside(j-1,m,H)
                        if 2*j>m+h0:
                            assert inside(j-1,m-1,H) and inside(j-1,m,H)
                            p=m-j+h0
                            assert n-H<=p<j and inside(p,2*p-h0,H)
                            assert n-j<H
                            if inside(j,m,s):
                                assert inside(j,m-1,H)
                                outer+=int(not inside(j,m-1,s))
                                assert inside(p,2*p-h0,s)
                        if m>m0-s and j:
                            assert inside(j,m-1,s) and inside(j-1,m-1,s)
                        k=n-j
                        assert 2*(j+1)-m <= h0+H+2-k
    assert outer>0
    print("Triangle (n,h0,s), cells, extra-level uses:",pairs,cells,outer)


def shifted():
    X,z=S.symbols("X z")
    w=S.Rational(13,7)
    # Exact moments of S(t)=(2-t)^8/8! on [0,2] at t=0 (zero above 2).
    def a(i):
        return S.Integer(2)**(i+8)/S.factorial(i+8) if i>=-8 else S.S.Zero
    cases=0
    shifts=0
    remainders=0
    for n in range(3,10):
        for h0 in range(2,n+1,2):
            m=2*n-h0
            old=None
            for q in range(m//2,n+1):
                # Power basis, natural unscaled variable.
                G=S.Matrix(q,q,lambda i,k:a(int(m-i-k)))
                c=G.inv()*S.Matrix([-a(m-q-i) for i in range(q)])
                monic=S.Poly(X**q+sum(c[i]*X**i for i in range(q)),X)
                J=S.zeros(q)
                for i in range(1,q):
                    J[i,i-1]=1
                for i in range(q):
                    J[i,q-1]=-c[i]
                chi=S.Poly(sum(monic.nth(q-i)*z**i for i in range(q+1)),z)
                assert chi.as_expr()==S.expand((S.eye(q)-z*J).det(method="domain-ge"))
                e=a(m-2*q)+sum(c[i]*a(m-i-q) for i in range(q))
                assert (-1)**q*e>0
                v=S.eye(q)[:,0]
                row=S.Matrix([[a(m-i) for i in range(q)]])
                coeff=[]
                for i in range(4*n+20):
                    coeff.append((row*v)[0])
                    v=J*v
                assert all(coeff[j]==a(m-j) for j in range(2*q))
                assert a(m-2*q)-coeff[2*q]==e
                if old is not None:
                    past,cp,ep=old
                    prod=cp*chi
                    for j in range(len(coeff)):
                        val=sum(prod.nth(k)*(coeff[j-k]-past[j-k])
                                for k in range(min(j,prod.degree())+1))
                        assert val==(ep if j==2*q-2 else 0)
                    shifts+=1
                old=coeff,chi,e
            # Work with signed jets (-d/dt)^j at the origin.
            p=chi**2
            Q=S.Poly(monic.as_expr().subs(X,w*X)/w**n,X)
            QQ=Q**2
            for j in range(2*n+20):
                residual=sum(p.nth(k)*(a(k-j)-coeff[m+j-k])
                             for k in range(min(j,2*n)+1))
                if j<h0:
                    assert residual==0
                else:
                    k=j-h0
                    g=sum(QQ.nth(i)*w**(m-i)*a(m-i-k) for i in range(2*n+1))
                    assert residual==w**h0*g
            # Invert p(V) on signed Taylor data and check (11) including
            # the ordinary s-th derivative on the right, for odd and even s.
            count=2*n+20
            inv=[S.S.One]
            for j in range(1,count):
                inv.append(-sum(p.nth(i)*inv[j-i] for i in range(1,min(2*n,j)+1)))
            # The signed jets of g are computed directly from the polynomial model.
            gj=[sum(QQ.nth(i)*w**(m-i)*a(m-i-j) for i in range(2*n+1))
                for j in range(count)]
            for s in (1,2,3,6):
                h=h0+s
                ds=[(-1)**s*gj[j+s] for j in range(count-s)]
                for j in range(count):
                    exact=a(-j)
                    approx=coeff[m+j]+w**h0*sum(inv[j-h0-i]*gj[i]
                            for i in range(min(j-h0+1,s)))
                    remainder=(-1)**s*w**h0*sum(inv[j-h-i]*ds[i]
                            for i in range(j-h+1))
                    assert exact-approx==remainder
                remainders+=1
            cases+=1
    print("Shifted identities, adjacent quadratures:",cases,shifts)
    print("Inverted remainder with odd and even derivative orders:",remainders)


def windows():
    x,y,z,q,k,s0,s,r,u=S.symbols("x y z q k s0 s r u",positive=True)
    for m in range(1,21):
        # Rodrigues and the vanishing boundary data for integration by parts.
        p=S.Poly(x**m*(1-x)**m,x)
        for j in range(m):
            assert p.eval(0)==p.eval(1)==0
            p=p.diff()
        assert p==S.Poly(S.factorial(m)*S.legendre(m,1-2*x),x)
        assert S.integrate(x**m*(1-x)**m,(x,0,1))==S.factorial(m)**2/S.factorial(2*m+1)
    Gaussian=S.exp(-(x+q*y)**2/(4*q))
    assert S.simplify(q*Gaussian.diff(x)-Gaussian.diff(y))==0
    # The extra phase from the tilted frequency distribution is positive.
    assert S.factor(k*s0**2/s+k*s-2*k*s0-k*(s-s0)**2/s)==0
    assert S.factor((k*(s-s0)**2/(s*r**3)).subs(s,s0+r*r*u)
                    -k*r*u**2/(s0+r*r*u))==0
    # Parabolic minimum and normalized correction to a_s.
    v,d,B=S.symbols("v d B")
    assert S.simplify(S.integrate(1/(1+x),(x,0,1))-S.log(2))==0
    P,C,Y,p=S.symbols("P C Y p")
    E=P**2+2*Y**2-4*C*Y*p-4*C**2*Y**2*(1-p**2)/P**2
    assert S.factor(E.diff(p).subs(p,P**2/(2*C*Y)))==0
    assert S.expand(E.subs({p:1,P:S.sqrt(2)*z,C:z+v})-2*(z-Y)**2+4*v*Y)==0
    t=1+x*d
    den=1+x*(d/(2*(1-s))+u-B/2)
    contraction=t*(1-s)/(1-t*s)*(1-x*B)/den**2
    assert S.factor(contraction.diff(x).subs(x,0)+2*u)==0
    print("Window identities to degree 20, Gaussian, phase, contact and slope OK")


def constants():
    ctx.prec=160
    b=arb.pi()/8
    sigma=2*arb(2).sqrt()
    y0=sigma*b
    d=y0-1
    K=d*(y0/2).log()
    assert abs(4*b/sigma-y0/2)<arb("1e-40")
    assert abs(4*(K+d*arb(2).log())-4*d*y0.log())<arb("1e-40")
    assert arb("0.04650674538880")<4*d*y0.log()<arb("0.04650674538882")
    print("K0 =",K.str(28))
    print("C0 =",(4*d).str(28))
    print("C1 =",(4*d*y0.log()).str(28))
    # Feasible parameters on both sides, not determinant thresholds.
    for den in [10,100,1000,10000,100000]:
        gap=arb(1)/den
        omega=gap/10
        y1=y0*(1-gap)
        zeta=gap**2/10
        assert y1>arb("0.1") and 3*omega+d*(y0/y1).log()<gap
        assert (y0+zeta)*y1<y0*y0 and 4*zeta*y1<2*(y0-y1)**2
        B=100/gap
        assert B>8/b
        margin=gap-d*(1+2/(b*B)).log()-3*b*gap/2
        assert margin>gap/3
        assert gap*(16/gap)/2>6
    print("Two-sided parameter margins for gaps 10^(-1) through 10^(-5) OK")
    print("Finite checks do not certify the asymptotic inputs.")


if __name__=="__main__":
    triangle()
    shifted()
    windows()
    constants()
