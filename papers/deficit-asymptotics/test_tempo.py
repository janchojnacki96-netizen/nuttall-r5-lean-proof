"""Check the two-saddle MODEL, not the original growing determinant.
Python 3 + mpmath. Increasing extra precision should leave the table unchanged.
"""
import mpmath as m
import sys
extra=int(sys.argv[1]) if len(sys.argv)>1 else 55
def run(k):
    m.mp.dps=k+extra
    q=m.mpf(10)**k
    t0=m.mpf('0.1')
    B=2*m.log(2)
    C=m.mpf(9)/4-m.log(4)
    e0=1/m.lambertw(m.exp(m.mpf(5)/4-4*t0)*q/(4*m.pi))
    def geom(e,lam):
        R=m.findroot(lambda r:2/r-1-e*(m.log(r-lam*r/(2+e*r))+1-C),2)
        h=lam*R/(2+e*R)
        u=R-h
        return R,h,u,u-h,2*m.sqrt(u*h)
    l0=m.findroot(lambda l:geom(e0,l)[3],1+e0)
    p0=int(m.floor(q*l0))
    def model(e,lam):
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
        return H,theta,beta,w.real/e**3,a/e**3,dd.real
    choices=[]
    def root(f,x,y):
        # Secant iteration, allowing for absolute roundoff of order q*10^-dps.
        for _ in range(18):
            fx,fy=f(x),f(y)
            if abs(fy)<m.mpf('1e-21'):return y
            x,y=y,y-fy*(y-x)/(fy-fx)
        raise ArithmeticError(f(y))
    for p in range(p0,p0+5):
        l=m.mpf(p)/q
        ec=root(lambda e:model(e,l)[0],e0,e0-e0**3)
        th=model(ec,l)[1]
        target=(2*m.nint((th/m.pi-1)/2)+1)*m.pi
        choices.append((abs(th-target),l,ec,target,th))
    gap,l,ec,target,th=min(choices)
    def tune(phi):
        e=root(lambda e:model(e,l)[1]-phi,ec,ec+1/q)
        H,T,beta,x,a,curv=model(e,l)
        assert x>0 and curv>0
        t=t0+(1/e0-1/e+m.log(e/e0))/4
        assert t>0
        z=m.exp(H+1j*T)
        value=abs(1+z)**2-beta**2*abs(z)**2
        return value,beta/e,x,a,curv
    neg,ratio,x,a,curv=tune(target)
    pos=tune(2*m.pi*m.nint(th/(2*m.pi)))[0]
    assert neg<0<pos
    return [choices[1][4]-choices[0][4],gap,ratio,x,a,curv,neg/e0**2,pos]
print('Two-saddle model only. No finite-q sign certificate for the full determinant.')
print('log10(q) phase_step gap beta/eps x*/eps^3 a/eps^3 Re(Spp) Qminus/eps0^2 Qplus')
for k in [20,40,80,160]:
    print(k,*[m.nstr(x,10) for x in run(k)],flush=True)
