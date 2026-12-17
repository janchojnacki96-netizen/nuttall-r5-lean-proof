"""Alfa XLIV–XLVI. Python 3, SymPy and mpmath. Run without -O."""
import sympy as sp
from mpmath import mp
mp.dps=65

d,P,L,C,B,Z,x=sp.symbols('d P L C B Z x',real=True)
i=sp.I
k=1+d
def mul(u,v,n):
    return [sum((u[j]*v[l-j] for j in range(l+1)),sp.Integer(0)).expand() for l in range(n+1)]

def compose(coefs,u,n):
    ans=[sp.Integer(0)]*(n+1)
    power=[sp.Integer(1)]+ans[1:]
    for j,c in enumerate(coefs):
        for l in range(n+1-j):
            ans[l+j] += c*power[l]
        power=mul(power,u,n)
    return list(map(sp.expand,ans))

def weights():
    # z_v = x + log H'(z_v), x=log w-v
    n=4
    loghp=[0]+[-d*(-k)**(j-1)/sp.Integer(j) for j in range(1,n+1)]
    f=[sp.Integer(1)]
    for j in range(1,n+1):
        f.append(-f[-1]*(d+(j-1)*k)/j)
    z=[x]+[sp.Integer(0)]*n
    for j in range(1,n+1):
        z[j]=compose(loghp,z,j)[j]
    g=compose(f,z,n)
    t=mul(z,compose([f[j]/(j+1) for j in range(n+1)],z,n),n)
    return g,t
g,t=weights()
h=2*L-1
moments={-1:[sp.Rational(1,2),L],
          0:[1,0,-2*P**2/3,-3*Z/2],
          1:[0,-2,-4*h,-6*(h**2+1-P**2/3)+2*P**2,
             -8*(h**3+3*h*(1-P**2/3)+3*Z/2-2)+8*P**2*h]}
def moment(poly,j):
    return sum(c*moments[j][a] for (a,),c in sp.Poly(poly,x).terms())
def avg(poly):
    # x=C+iP+uniform[-B/2,B/2]
    return sum(c*sum(sp.binomial(a,j)*(C+i*P)**(a-j)*(B/2)**j/(j+1)
                     for j in range(0,a+1,2)) for (a,),c in sp.Poly(poly,x).terms()).expand()
def der(y):
    return sp.diff(y,x)
a1=-2*P*d
a2=2*P*k*d*C
R2=-2*(a1/2+moment(t[1],0))
L2=(a2+R2)/2-a1**2/8
R3=-2*(L2+a1*moment(der(t[1]),-1)+moment(t[2],0))
b2=R2-a1**2/4
b3=R3-a1*a2/2
u=-i*a1/2
v=R2/2-i*a2/2
f1=avg(g[1])
f2=avg(g[2])+u*avg(der(g[1]))
f3=avg(g[3])+u*avg(der(g[2]))+v*avg(der(g[1]))
W1=f1+avg(der(g[1]))
W2=f2+avg(der(g[2]))
D1=1+i*(1+a1/2)
D2=u**2-(a2+i*b2)/(2*i)-R2/2+b2/4+2*i*(i*a1/4-d*((1-i)/2+L))
A2=a2+i*b2
s2=-A2-a1*f1-2*i*f2-i*B**2/3
assert sp.expand(sp.re(s2))==0
v3=sp.im(s2).expand()
s3=-i*b3-A2*f1-a1*f2-2*i*f3-i*B**2/3*(3*W1-2*D1)
a3=sp.re(s3).expand()
v4=sp.im(s3).expand()
l3=R3/2-i*(a3/2-a1*R2/4+a1**3/48)
f4=avg(g[4])+u*avg(der(g[3]))+v*avg(der(g[2]))+u**2/2*avg(der(der(g[2])))+l3*avg(der(g[1]))
s4=-(a3+i*b3)*f1-A2*f2-a1*f3-2*i*f4-i*B**2/3*(3*W2-2*D2+3*(W1-D1)**2)
a4=sp.re(s4).expand()
t1=t[1]+der(t[1])
T2=a2-R2+a1**2/2+a1*moment(t1,0)+moment(t[2],1)
T3=(a3-R3+a1*L2+a2*a1/2+a2*moment(t1,0)
    +a1**2/2*moment(der(t1),-1)+b2/2*moment(t1,1)
    +a1*moment(t[2]+der(t[2]),0)+moment(t[3],1))
p3=sp.Poly((-(a3+T2)+(1+P*d)*v3)/2,d)
p4=sp.Poly((-(a4+T3)+(1+P*d)*v4)/2,d)

def exact_signs():
    # All endpoints here are rational. Enclose pi/2 by Machin's identity,
    # log 2 by atanh(1/3), and zeta(3) by an integral comparison.
    Q=sp.Rational
    def atan(y):
        z=sum((-1)**j*y**(2*j+1)/(2*j+1) for j in range(20))
        return z,z+y**41/41
    aa,ab=atan(Q(1,5))
    ba,bb=atan(Q(1,239))
    pl,pu=8*aa-2*bb,8*ab-2*ba
    ll=sum(Q(2,(2*j+1)*3**(2*j+1)) for j in range(20))
    lu=ll+Q(3,3**41)
    count=10000
    scale=10**17
    floor_sum=sum(scale//(j**3) for j in range(1,count+1))
    zl=Q(floor_sum,scale)+Q(1,2*(count+1)**2)
    zu=Q(floor_sum+count,scale)+Q(1,2*count**2)
    cl,cu=(pl-2*lu)/(pu-1),(pu-2*ll)/(pl-1)
    def outward(lo,hi):
        assert 0<lo<hi
        return Q(sp.floor(lo*10**11),10**11),Q(sp.ceiling(hi*10**11),10**11)
    boxes=[outward(*p) for p in [(pl,pu),(ll,lu),(cl,cu),(2*(ll-cu),2*(lu-cl)),(zl,zu)]]
    def bound(coef):
        lo=hi=0
        for powers,val in sp.Poly(coef,P,L,C,B,Z,domain=sp.QQ).terms():
            a,b=val,val
            for (l,r),j in zip(boxes,powers):
                a*=l**j
                b*=r**j
            lo+=min(a,b)
            hi+=max(a,b)
        return lo,hi
    assert p4.degree()==4
    for j,target in enumerate([-182446,-508574,-361292,-237322,-284415]):
        lo,hi=bound(p4.nth(j))
        assert Q(target-1,10**6)<lo<=hi<Q(target+1,10**6)<0
        print("XLVI  d^%d"%j, float(lo),float(hi))
    print("XLVI  all five strict coefficient bounds checked in QQ")

def numerical_phase():
    # Check the combined coefficient independently on the defining contour,
    # using the full implicit H and the exact saddle (no expansion of D).
    ell=mp.log(2)
    p=mp.pi/2
    cb=(p-2*ell)/(p-1)
    gap=2*(ell-cb)
    nodes=256
    angles=[2*mp.pi*(j+.5)/nodes for j in range(nodes)]
    points=[(1j*mp.cos(u+mp.j*.75*mp.sin(u)),(1+mp.j*.75*mp.cos(u))/nodes) for u in angles]
    for dd in [mp.mpf('.25'),mp.mpf(2)]:
        kk=1+dd
        data={d:dd,P:p,L:ell,C:cb,B:gap,Z:mp.zeta(3)}
        def val(expr):
            return mp.mpf(str(sp.N(sp.sympify(expr).subs(data),60)))
        errors=[]
        for e in [mp.mpf('1e-5'),mp.mpf('1e-7')]:
            aa=sum(val(c)*e**j for j,c in enumerate([0,a1,a2,a3,a4]))
            bb=2+val(b2)*e**2+val(b3)*e**3
            end=aa+mp.j*bb
            def saddle(w,v):
                logw=mp.log(w)-v
                z=logw
                for _ in range(5):
                    z-=(z+dd/kk*mp.log1p(kk*e*z)-logw)/(1+dd*e/(1+kk*e*z))
                return mp.expm1(mp.log1p(kk*e*z)/kk)/e,mp.exp(z+v)
            seq=[]
            for co,weight in points:
                w=aa+bb*co
                seq.append((w,weight*(2/w-1-e*saddle(w,0)[0])))
            assert abs(sum(v for w,v in seq))<10000*e**4
            delta=mp.re(sum(w*v for w,v in seq))/2-1
            def D(t):
                # The integral of 1/(xi-arg) on the original enclosing
                # contour is zero. Subtract the value before shrinking.
                arg=end+mp.j*t
                v_arg=2/arg-1-e*saddle(arg,0)[0]
                return -mp.j*mp.sqrt(2*bb+t)*sum((v-wt*v_arg)/(w-arg)
                        for (w,v),(_,wt) in zip(seq,points))
            def rhs(xi):
                w=end+mp.j*xi**2
                return e*(saddle(w,0)[0]-saddle(w,gap)[0])/D(xi**2)
            xi=gap*e
            for _ in range(6):
                xi=rhs(xi)
            w=end+mp.j*xi**2
            g0,g1=saddle(w,0),saddle(w,gap)
            cost=e*(w*(g0[0]-g1[0])-g0[1]+g1[1])
            action=2*mp.j*xi**3*mp.quad(lambda u:u*u*D((xi*u)**2),[0,1],method='gauss-legendre')-cost
            assert abs(mp.re(action))<10000*e**6
            observed=(delta+(1+p*dd)*mp.im(action)/(2*gap)-e**3*val(p3.as_expr()))/e**4
            errors.append(abs(observed-val(p4.as_expr())))
        print("XLVI  d =",dd,"quartic error",*[mp.nstr(a,6) for a in errors])
        assert errors[1]<errors[0]/50 and errors[1]<mp.mpf('.001')

def contact_test():
    p=mp.pi/2
    for k in map(mp.mpf,['.1','.25','.36','.4','.49']):
        def value(v):
            return (2*mp.cosh(v)*mp.atan(mp.exp(-v))-p*mp.exp(-(1-k)*v)*mp.cosh(v)**k)/v
        # Diagnostic search, no assertion of uniqueness for the global maximum.
        grid=[mp.mpf('0.01')*mp.exp(mp.mpf(j)/30) for j in range(310)]
        top=max(range(len(grid)),key=lambda j:value(grid[j]))
        l,r=grid[top-1],grid[top+1]
        for _ in range(120):
            a,b=(2*l+r)/3,(l+2*r)/3
            if value(a)<value(b):
                l=a
            else:
                r=b
        vmax=(l+r)/2
        cost=value(vmax)
        print("XLIV  k =",k,"contact",mp.nstr(vmax,10),"C ~",mp.nstr(cost,10))
        assert cost>max(0,p*(1-k)-1)
        for theta in map(mp.mpf,['0','.3','.9']):
            S=(cost+mp.mpf('.01'))*(1-theta)
            assert 1+S>p*(1-k)*(1-theta)
            for v in grid[:285]+[vmax]:
                l=mp.cosh(v)
                X=2/(1+mp.exp(2*v))
                y=p*(theta+(1-theta)*X)**(1-k)
                alpha=2*mp.atan(mp.exp(-v))
                assert l*(alpha-y)-S*v<0
                # (44.5) on the return line and (44.6).
                Y=max(0,alpha-S*v/l)
                Y=(y+Y)/2
                for u in (v,v+1):
                    ell=mp.cosh(u)
                    x0=2/(1+mp.exp(2*u))
                    ang=2*mp.atan(mp.exp(-u))
                    U=ell*ang-x0
                    A3=u-mp.tanh(u)
                    shifted=U+X-S*(1+A3-X)-ell*Y-(1+S)*(X-x0)
                    assert shifted<0 and abs(shifted-(ell*(ang-Y)-S*u))<mp.mpf('1e-50')*max(1,abs(shifted))

def taylor_test():
    rho=mp.lambertw(1/mp.e)
    maximum=4*(1+rho)*mp.log(1+1/rho)
    print("XLV   H* =",mp.nstr(maximum,14))
    for j in range(1,501):
        x=rho-(rho+1)*j/501
        z=x+mp.j*mp.sqrt(mp.exp(-2*(1+x))-x*x)
        assert 4*mp.re((1+z)*mp.log(1+1/z))<maximum
    # Exact leading potential as in (30.1); evaluate the change in J at
    # the fixed limiting abscissa. This does not trace the perturbed arc.
    for scale in [4,11]:
        errors=[]
        for j in [10,24,44]:
            e=mp.mpf(10)**-j
            h=scale*e/mp.log(1/e)
            lam=2+2*e-h
            lo,hi=mp.mpf(2),mp.mpf(3)
            for _ in range(205):
                R=(lo+hi)/2
                gap=R*(1-lam/(2+e*R))
                if 2/R>1+e*mp.log(gap):
                    lo=R
                else:
                    hi=R
            d=1-2*gap/R
            omega=mp.sqrt(1-d*d)
            angle=mp.acos(-d)
            def J(z,root):
                return (2*omega**2/(root+z+d)/e+2*R*z*mp.log((1+z+root)/(2*z))-R*(1+d))
            def arc(t):
                z=mp.exp(mp.j*t)
                root=mp.exp(mp.j*t/2)*mp.sqrt(2*max(0,d+mp.cos(t)))
                return mp.im(J(z,root))
            # Integrate Re(i J) from angle down to zero, then along R+.
            split=[0]+[angle-10**(-mp.mpf(m)) for m in range(0,j//2+3,2)]+[angle]
            change=mp.quad(arc,split,method='gauss-legendre',maxdegree=6)
            change+=mp.quad(lambda z:J(z,mp.sqrt(1+2*d*z+z*z))/z,[1,rho])
            errors.append(abs(change-(maximum-scale)))
        print("XLV   H =",scale,"errors of scaled change",*[mp.nstr(z,6) for z in errors])
        assert errors[2]<errors[1]<errors[0] and errors[2]<1

def quarter_bound():
    # Bound (41.7) over the whole half-line, k=1/4. Intervals below
    # are integer pairs in units 10^-24. Inputs to mul/div are positive.
    from math import isqrt, factorial
    scale=10**24
    one=(scale,scale)
    def up(n,m):
        return -((-n)//m)
    def add(a,b):
        return (a[0]+b[0],a[1]+b[1])
    def sub(a,b):
        return (a[0]-b[1],a[1]-b[0])
    def mul(a,b):
        assert min(a[0],b[0])>=0
        return (a[0]*b[0]//scale,up(a[1]*b[1],scale))
    def div(a,b):
        assert a[0]>=0 and b[0]>0
        return (a[0]*scale//b[1],up(a[1]*scale,b[0]))
    def frac(n,m):
        return (n*scale//m,up(n*scale,m))
    def root(a):
        return (isqrt(scale*a[0]),isqrt(scale*a[1])+1)
    def atan(y):
        assert y[1]<=(scale*51)//100
        value=(0,0)
        power=y
        square=mul(y,y)
        for j in range(32):
            term=mul(power,frac(1,2*j+1))
            value=(sub if j%2 else add)(value,term)
            power=mul(power,square)
        return value[0],value[1]+power[1]
    p=sub(mul(frac(8,1),atan(frac(1,5))),mul(frac(2,1),atan(frac(1,239))))
    step=(0,0)
    for j in range(9):
        step=(sub if j%2 else add)(step,frac(1,1000**j*factorial(j)))
    step=sub(step,(0,1))
    xx=one
    for j in range(1,4001):
        xx=mul(xx,step)
        if j<100:
            continue
        angle=atan(xx) if xx[1]<=scale//2 else sub(mul(p,frac(1,2)),atan(div(sub(one,xx),add(one,xx))))
        y=add(one,mul(xx,xx))
        H=div(mul(y,angle),xx)
        R=mul(p,mul(root(xx),root(root(mul(y,frac(1,2))))))
        numerator=sub(H,R)
        assert numerator[1]+scale//(4*10**6)<frac(267553*j,10**9)[0]
        if j==1474:
            assert numerator[0]>frac(267552*j,10**9)[1]
    # N'' >= -2, grid error <= 1/(4*10^6).
    # At zero the Taylor upper bound uses pi/2 < 11/7.
    assert p[1]<frac(11,7)[0]
    assert 3*sp.Rational(11,7)/4-1+sp.Rational(11,140)<sp.Rational(267553,10**6)
    # At infinity H <= 1+exp(-8) < 1+1/256 since exp(1)>2.
    assert sp.Rational(257,256)<4*sp.Rational(267553,10**6)
    print("XLIV  0.267552 < C(1/4) < 0.267553 (integer enclosures)")

if __name__=='__main__':
    exact_signs()
    numerical_phase()
    contact_test()
    quarter_bound()
    taylor_test()
    print("PASS. Integer/rational enclosures cover C(1/4) and the XLVI polynomial signs.")
    print("Finite diagnostics do not establish the analytic contour estimates.")
