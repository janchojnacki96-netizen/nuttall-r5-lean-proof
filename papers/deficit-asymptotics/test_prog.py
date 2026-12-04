"""Part IV. Diagnostic for phase rounding and transfer, not a computation of m(r).
Python 3 + mpmath. Increasing extra precision should leave the table unchanged.
"""
import mpmath as m
import sys
extra=int(sys.argv[1]) if len(sys.argv)>1 else 55
def run(k):
    m.mp.dps=k+extra
    r=m.mpf(10)**k
    B=2*m.log(2)
    C=m.mpf(9)/4-m.log(4)
    def eps(q):return 1/m.lambertw(m.exp(m.mpf(5)/4)*q/(4*m.pi))
    def geom(e,lam):
        R=m.findroot(lambda r:2/r-1-e*(m.log(r-lam*r/(2+e*r))+1-C),2)
        h=lam*R/(2+e*R)
        u=R-h
        return R,h,u,u-h,2*m.sqrt(u*h)


    def model(q,e,lam):
        R,h,u,a,b=geom(e,lam)
        A=a+1j*b
        def phase(w,der=False):
            T=m.sqrt((w-a)**2+b*b)
            v=(a-w+T)/(2*u)
            z=-h/(u*v)
            if der:
                return 2/R*(v/(1-v)-z/(1-z))-e*m.log((1-v)/(1-z))-B*e
            return ((2/R-e)*u*(v-z)+(2-e*w)*m.log((1-v)/(1-z))
                    -lam*m.log(v/z)-B*e*w)
        # Solve using local square-root variable with a specified analytic sheet.
        def ds(s):
            w=A+1j*s*s
            T=1j*s*m.sqrt(2*b+s*s)
            v=(a-w+T)/(2*u)
            z=-h/(u*v)
            return 2/R*(v/(1-v)-z/(1-z))-e*m.log((1-v)/(1-z))-B*e
        st=m.findroot(ds,B*e)
        w=A+1j*st**2
        assert w.real>a and w.imag>b
        S=phase(w)
        dd=m.diff(ds,st)/(2j*st)
        assert abs(phase(w,True))<m.mpf('1e-30')
        assert dd.real>0
        v=(a-w+m.sqrt((w-a)**2+b*b))/(2*u)
        D=u**m.mpf('.875')*(1-v)**m.mpf('1.75')
        g=m.log((w-A)/(w-A.conjugate()))/4
        gp=(1/(w-A)-1/(w-A.conjugate()))/4
        beta=abs(m.sinh(2*g.real))/(2*w.imag*abs(gp))
        pref=w**m.mpf('1.75')*1j*gp/D**2/m.sqrt(4*m.pi*q*dd)
        H=q*S.real+m.log(abs(pref))
        theta=q*S.imag+m.arg(pref)
        return H,theta,beta,w.real/e**3,a/e**3,dd.real,S.real
    def root(f,x,y):
        fx=f(x)
        for _ in range(18):
            fy=f(y)
            if abs(fy)<m.mpf('1e-25'):return y
            x,y,fx=y,y-fy*(y-x)/(fy-fx),fy
        raise ArithmeticError(f(y))
    def base(q):return model(q,eps(q),r/q)
    Q=root(lambda q:base(q)[0],r/(1+eps(r)),r/(1+eps(r)+eps(r)**2))
    e=eps(Q)
    theta=base(Q)[1]
    period=m.pi/B
    y0=period*m.frac((theta-m.pi)/(2*m.pi))
    A=2*Q-2*y0+1
    n=int(m.ceil(A))
    def point(n,j,y):
        q=m.mpf(n)/2
        H,th,beta,*_=model(q,eps(q)+y/q,(r-j)/q)
        omega=(2*m.nint((th/m.pi-1)/2)+1)*m.pi
        h,z=H/(2*B*e),(th-omega)/(2*B*e)
        D=abs(1+m.exp(H+1j*th))**2-beta**2*m.exp(2*H)
        return h,z,D/(2*B*e)**2,th
    def tune(n):
        w=(2*m.floor((theta-m.pi)/(2*m.pi))+1)*m.pi
        y=root(lambda y:point(n,0,y)[-1]-w,y0,y0+e)
        return y,point(n,0,y)
    y,(h,z,Dlo,_)=tune(n-1)
    yu,(_,_,Dhi,_)=tune(n)
    # At n-1 test the transfer of this one diagnostic point.
    if abs(h)<=m.mpf('.25'):s,j=1,1
    elif h>0:s,j=.5,1
    else:s,j=.5,0
    yp=max(m.mpf(0),y+e*(z+s))
    hp,zp,Dp,_=point(n-1-int(2*s),j,yp)
    return [y0,m.frac(A),n-2*Q,y,yu,Dlo,Dhi,Dp,hp,zp]
print('Two-point model only. D is divided by (2 B eps)^2. No test of all y or all minors.')
print('log10(r) y0 frac(A) ceil(A)-2Q y_lower y_upper D_lower D_upper D_transfer h_new z_new')
for k in [40,80,120,160,240]:
    print(k,*[m.nstr(x,9) for x in run(k)],flush=True)
