"""Interval enclosures at positive-axis saddle collisions.
For each k, x>0 is the unique solution of
A*x**3=a*b**2+k**2/(4*x), A=1-(1-1/lambda)**2.
The continuous residual E=k-2-2*A*x**2-a*b**2/x vanishes precisely
when P(x)=P'(x)=0. All brackets are checked, not inferred from point
root finding. No claim about Hankel determinant asymptotics.
Requires mpmath; run with assertions enabled.
"""
from mpmath import iv
iv.dps=55
I=iv.mpf

def ab(k):
    a=iv.sqrt((k-2+2*iv.sqrt(k*k-k+1))/6)
    b=iv.sqrt(2-k+2*a*a)
    return a,b

def verify(lam,klo,khi,xlo,xhi,Hlo,Hhi):
    L=I(lam); delta=1-1/L; A=1-delta**2
    def f(k,x):
        a,b=ab(k)
        return A*x**3-a*b*b-k*k/(4*x)
    def E(k,x):
        a,b=ab(k)
        return k-2-2*A*x*x-a*b*b/x
    def refine(k):
        l=I(4);h=I(10)
        assert f(k,l).b<0 and f(k,h).a>0
        for _ in range(100):
            mid=(l+h)/2; v=f(k,mid)
            if v.b<0:l=mid
            elif v.a>0:h=mid
            else:break
        return I([l.a,h.b])
    kl=I(klo);kh=I(khi);k=I([kl.a,kh.b])
    el,eh=E(kl,refine(kl)),E(kh,refine(kh))
    assert el.b<0 and eh.a>0
    # Common bracket for x(k) over the entire kappa interval.
    xl,xh=I(xlo),I(xhi)
    assert f(k,xl).b<0 and f(k,xh).a>0
    x=I([xl.a,xh.b]); a,b=ab(k); rr=iv.sqrt(a*a+b*b); q=b/(rr+a)
    T=iv.sqrt((x-a)**2+b*b);v=(x-a+T)/b
    assert x.a>a.b and v.a>1 and (v-q).a>0
    H=(x+a)*T+(2-k)*iv.ln(v)+k*iv.ln((v-q)/(1+q*v))-delta*x*x
    assert H.a>I(Hlo) and H.b<I(Hhi), (lam,H)
    P2=12*A*x*x+2*(2-k);assert P2.a>0
    print('lambda',lam,'kappa',k,'x',x,'H',H,'P second derivative',P2)
    print('  endpoint residuals',el,eh)

verify(305,'2.62968650','2.62968653','5.8826289','5.8826295','-0.00035','-0.00031')
verify(306,'2.62884702','2.62884706','5.8880703','5.8880710','0.00071','0.00076')
verify(500,'2.51653641','2.51653643','6.7794737','6.7794741','0.1508','0.1509')
print('PASS: sign of H at collisions changes between lambda=305 and 306.')
