"""Local checks only. Python 3, mpmath, sympy. Run without -O."""
import mpmath as m
import sympy as s
m.mp.dps=65
lg=m.log
C=m.mpf(9)/4-2*lg(2)
err={}
def check(name,x,y):
    e=abs(x-y)/max(1,abs(x),abs(y))
    assert e<m.mpf('1e-43'), (name,e)
    err[name]=max(err.get(name,0),e)
# Mellin transform of phi directly, X=exp(v), t=log(X/pi)/4
for z in [3+2j,7-1j]:
    g=lambda v:(m.exp(v)/m.pi)**((z+1)/4)*m.exp(v)*(2*m.exp(v)-3)*m.exp(-m.exp(v))/4
    check('Mellin integral',m.quad(g,[-125,-20,0,3,7]),(z-1)*m.gamma((z+5)/4)/(8*m.pi**((z+1)/4)))
for q in [10**4,10**12,10**30]:
 for X in [m.pi,m.mpf(q)/10,50*m.mpf(q)]:
    e=1/m.lambertw(m.exp(m.mpf(5)/4)*q/(4*X))
    d=4*q*e
    V=lambda w:2*lg(w)-w-e*w*(lg(w)-C)
    # Compare log derivatives after cancelling common factors Z, Gamma, z-1.
    w=m.mpc(3,1)
    check('weight log derivative',-2*q/w-d*lg(X)/4,
          -q*m.diff(V,w)-d*lg(d*w/4)/4)
    for lam in [m.mpf(1)/2,1,1+m.mpf('.85')/lg(q)]:
        fun=lambda R:2/R-1-e*(lg(R-lam*R/(2+e*R))+1-C)
        lo,hi=m.mpf(0),m.mpf(100)
        for _ in range(230):
            mid=(lo+hi)/2
            if fun(mid)>0: lo=mid
            else: hi=mid
        R=mid
        check('endpoint equation',fun(R),0)
        h=lam*R/(2+e*R)
        u=R-h
        a,b=u-h,2*m.sqrt(u*h)
        assert a>0
        T=lambda w:m.sqrt((w-a)**2+b*b)
        v=lambda w:(a-w+T(w))/(2*u)
        G=lambda w:(2/R-e)*u*v(w)+(2-e*w)*lg(1-v(w))-lam*lg(v(w))+lam*lg(h)-e*h
        M=lambda w:2/(R*w)+e*m.quad(lambda s:1/((1-s)*(u+h*s)+s*w),[0,1])
        for w in [a+b/2+1j*b/3,a+b+2j*b]:
            check('phase derivative',m.diff(lambda z:2*G(z)-V(z),w),T(w)*M(w))
        assert M(a+2j*b).real>0
# Exact finite polynomial table, including the next degree correction.
w,z=s.symbols('w z')
for M,j in [(7,3),(12,4)]:
 for b in [s.Integer(0),s.Rational(2,5)]:
    u=s.Rational(7,3)
    D=1-w*z-b*(1-w)*(1-z)
    def mat(poly):
        return s.Matrix(j,j,lambda i,l:poly.coeff_monomial(w**i*z**l)/s.sqrt(s.binomial(M,i)*s.binomial(M,l)))
    Cb=mat(s.Poly(D**M,w,z))
    geom=sum(w**i for i in range(j))*sum(z**i for i in range(j))
    direct=Cb-u/(M+1)*mat(s.Poly(D**(M+1)*geom,w,z))
    U=s.Matrix(j,j,lambda i,l:s.sqrt(s.binomial(M,l)/s.binomial(M,i)) if i>=l else 0)
    Vb=U-(1+b)*s.eye(j)/2
    assert s.simplify(direct-Cb+u/(M+1)*(Vb*Cb+Cb*Vb.T))==s.zeros(j)
    t=s.sqrt((1-b)/(1+b))
    S=s.diag(*[t**(s.Rational(M,2)-i) for i in range(j)])
    O=mat(s.Poly((s.sqrt(1-b*b)*(1-w*z)+b*(w+z))**M,w,z))
    assert s.simplify(Cb-S*O*S)==s.zeros(j)
# Gamma identity in section 2.
for q,p in [(4,3),(5,6),(7,9)]:
    L=2*q-p
    x=[s.Rational(i+1,10*p) for i in range(p)]
    A=s.Matrix(p,p,lambda i,j:x[i]**j*(1-x[i]/(L+j)))
    poly=s.Poly(s.prod(1-w*t for t in x),w)
    rhs=sum(poly.nth(i)*s.gamma(2*q-i)/s.gamma(2*q) for i in range(p+1))
    assert A.det()==s.prod(x[i]-x[l] for i in range(p) for l in range(i))*rhs
print('Exact polynomial and Gamma identities passed for the listed examples.')
for key,val in err.items(): print(key,'max scaled discrepancy',m.nstr(val,6))
print('These finite checks do not prove the asymptotic theorem.')
