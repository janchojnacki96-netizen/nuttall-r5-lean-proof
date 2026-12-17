"""Internal checks for LVI-LIX, mpmath only. No operator estimates."""
from mpmath import mp
mp.dps=68
i=mp.j
pi=mp.pi
if not __debug__:
    raise RuntimeError("Run without -O")


def moving_endpoint():
    # Test (56.2) on h(x)=1+x^2, q=1; direct path vs radial integrals.
    # E=w^n exp(wx)(h(x)/w-h'(x)/w^2+h''(x)/w^3).
    def rad(u):
        return 2+mp.cos(u)/4
    def xb(u):
        return -(1+mp.cos(2*u)/10)*mp.exp(-i*u)
    def dx(u):
        return -i*xb(u)+mp.sin(2*u)*mp.exp(-i*u)/5
    def w(u):
        return rad(u)*mp.exp(i*u)
    def dw(u):
        return (i*rad(u)-mp.sin(u)/4)*mp.exp(i*u)
    for n in [-2,0,1,3]:
        def E(z,x):
            return z**n*mp.exp(z*x)*((1+x*x)/z-2*x/z**2+2/z**3)
        def ray(u):
            return mp.quad(lambda a:E(a*mp.exp(i*u),xb(u))*mp.exp(i*u),
                           [rad(u),mp.inf])
        def rhs(u):
            c=-mp.re(mp.exp(i*u)*xb(u))
            return (1+xb(u)**2)*dx(u)*mp.exp(i*(n+1)*u)*mp.gammainc(n+1,c*rad(u),mp.inf)/c**(n+1)
        for a in [mp.mpf('.7'),mp.mpf('2.8')]:
            left=ray(a)-ray(-a)+mp.quad(lambda u:E(w(u),xb(u))*dw(u),[-a,0,a])
            right=mp.quad(rhs,[-a,0,a])
            assert abs(left-right)<mp.mpf('1e-49')
    print("8 moving endpoints, including orientation of both radial exits")


def geometry():
    prev=mp.inf
    for j in range(1000):
        u=pi*j/2000
        z=mp.exp(2*i*u)
        val=4*mp.re((1+z)*mp.log(1+1/z))
        assert abs(val-8*(mp.cos(u)**2*mp.log(2*mp.cos(u))+u*mp.sin(u)*mp.cos(u)))<mp.mpf('1e-57')
        assert val<prev
        prev=val
    for x in range(-20,21):
        for y in range(10,31):
            z=mp.mpc(x,y)/10
            root=mp.sqrt(1+z*z)
            if x<0:
                root=-root
            assert mp.re(root-z)*x>=-mp.mpf('1e-59')
    print("1000 circular costs, 861 horizontal derivatives")


def saddle(L,th,lam):
    # Potential (30.1) with e=eps. This tests the leading model, not the
    # full H_L. Keep the actual square-root change of variable for x.
    e=1/(2*L*(1-th))
    gap=2+2*e-lam
    def eq(R):
        D=R*(1-lam/(2+e*R))
        return 2/R-1-e*mp.log(D)
    R=mp.findroot(eq,2/(1+e*mp.log(gap)),solver='newton')
    d=2*lam/(2+e*R)-1
    C=mp.sqrt((1-d)/2)
    a=-R*d
    b=R*mp.sqrt(1-d*d)
    A=a+i*b
    def der(w):
        s=w/R
        # along the logarithmic arc |s| is within O(e*|log e|) of one
        # use separate factors for the branch at A
        root=mp.sqrt(1-w/A)*mp.sqrt(1-w/mp.conj(A))
        H=mp.log((1+s+root)/(2*C*mp.sqrt(s)))
        return 2*root/w+2*e*H-1-e*mp.log(w)
    def Y(z):
        return mp.sqrt(1+z/L)
    def x(z):
        return -(th+Y(z))/(1-th)
    w,z=mp.findroot((lambda w,z:der(w)+x(z),
                     lambda w,z:w/Y(z)+mp.exp(z)),(2,mp.log(2)+i*pi))
    start=-A-e*A*(mp.log(A)-1)+i*pi*lam
    delta=mp.log(w)-mp.log(A)
    def integrand(t):
        point=A*mp.exp(delta*t*t)
        return 2*t*delta*point*der(point)
    action=start+mp.quad(integrand,[0,mp.mpf('.01'),mp.mpf('.1'),1])+w*x(z)-e*mp.exp(z)
    return action,w,z,2*mp.log((w-a+mp.sqrt((w-a)**2+b*b))/b)


def phase():
    # Compare gradients to independent finite differences at fixed q.
    H=mp.mpf('5.4')
    errors=[]
    for B in [10,20,40,80]:
        mp.dps=max(68,int(B*.7)+42)
        e=mp.exp(-B)
        th=e/30
        L=1/(2*(1-th)*e)
        lam=2+2*e-H*e/B
        F,w,z,der=saddle(L,th,lam)
        assert abs(z-mp.log(2)-i*pi)<20*e
        assert abs(w-2)<30*e
        target=8*mp.log(2)-H-4*th/e
        errors.append(abs(mp.re(F)/e-target))
        print("B",B,"model error in normalized action",mp.nstr(errors[-1],8))
        refined = target-H*(mp.log(B)+mp.log(8/H)+1)/B
        refined_error = abs(mp.re(F)/e-refined)
        assert refined_error < errors[-1]
        if B==80:
            assert refined_error < mp.mpf("1e-29")
        print("model error after h correction",mp.nstr(refined_error,8))
        if B==10:
            h=mp.mpf('1e-15')
            dl=(saddle(L,th,lam+h)[0]-saddle(L,th,lam-h)[0])/(2*h)
            assert abs(dl-der)<mp.mpf('1e-15')
            def shifted(v):
                L1=mp.findroot(lambda x:x-L+mp.log(x/L)+mp.log((1-v)/(1-th)),L)
                return saddle(L1,v,lam)[0]
            dt=(shifted(th+h)-shifted(th-h))/(2*h)
            assert abs(mp.re(dt)+4)<mp.mpf('.02')
            assert abs(mp.im(dt)/e-2*pi)<mp.mpf('.04')
            rate=mp.im(dl)-mp.re(dl)*mp.im(dt)/mp.re(dt)
            assert rate>0
            print("model time slopes and phase slope",mp.nstr(dt,12),mp.nstr(rate,10))
    assert errors[2]<errors[1]<errors[0]
    mp.dps=68
    print("4 model saddle pairs and centered derivative checks")


if __name__=="__main__":
    geometry()
    phase()
    moving_endpoint()
