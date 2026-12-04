"""Estimate the Part IV three-value interval. Model only, no effective cutoff.
Run python prognoza.py R [extra_digits]. R must be a large positive integer.
Uses mpmath, not interval arithmetic. Near ties repeat at increased precision.
"""
import sys
import mpmath as m
from functools import lru_cache

def predict(integer,extra=55):
    if integer<10000000000 or extra<40:
        raise ValueError("Use a large positive integer and >=40 guard digits. These are numerical settings only.")
    m.mp.dps=len(str(integer))+extra
    r=m.mpf(integer)
    B=2*m.log(2)
    C=m.mpf(9)/4-m.log(4)
    @lru_cache(None)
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
    # Sec. 5, (10a). From (4), |h| <= sqrt(1/4+sqrt(e)) implies
    # y <= d-j+1 for sufficiently large r. Discard only the rest.
    cutoff=m.mpf('.25')+m.sqrt(e)
    for level in range(int(m.floor(2*Q+24)),int(m.ceil(2*Q-24))-1,-1):
        d=Q-m.mpf(level)/2
        for j in range(16):
            top=min(m.mpf(51),d-j+1)
            if top<0:break
            def at(y):return point(level,j,y)
            def output(y,data):
                return dict(r=integer,rounded=n,center=level,
                            candidates=(level-1,level,level+1),
                            j=j,y=m.nstr(y,13),
                            slack=m.nstr(cutoff-data[0]**2-data[1]**2,12),
                            frac_A=m.nstr(m.frac(A),12),y0=m.nstr(y0,12))
            left=at(m.mpf(0))
            if left[0]**2+left[1]**2<=cutoff:return output(0,left)
            if top==0:continue
            hi=left[-1]
            lo=at(top)[-1]
            if not lo<hi:raise ArithmeticError('Phase is not decreasing on the test interval.')
            k=int(m.floor((hi-m.pi)/(2*m.pi)))
            while True:
                target=(2*k+1)*m.pi
                if target<lo:break
                y=root(lambda t:at(t)[-1]-target,m.mpf(0),top)
                if y < -m.mpf('1e-21') or y>top+m.mpf('1e-21'):
                    raise ArithmeticError('Phase inversion outside interval.')
                data=at(max(y,0))
                if data[0]**2+data[1]**2<=cutoff:return output(y,data)
                k-=1
    raise ArithmeticError('No accepted candidate. Check precision and asymptotic assumptions.')

if __name__=='__main__':
    answer=predict(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 55)
    print('Conditional asymptotic prediction only. No certified finite-r threshold.')
    print('rounded is the density-one formula; candidates use the uniform model.')
    for key,val in answer.items():print(key,val)
