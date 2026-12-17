"""Finite checks for CVII-CVIII. These do not test the asymptotic conclusion."""
from itertools import product
import numpy as np


def periodic():
    count=0
    for m in range(1,8):
        j=np.arange(m)
        mat=np.exp(2j*np.pi*np.outer(j,j)/m)/m
        for word in product((-1,0,1), repeat=m):
            if not any(word):
                continue
            b=np.array(word)
            D=mat@b
            assert np.max(np.abs(D))>=1/m-1e-12
            assert np.max(np.abs(mat@np.roll(b,1)-D*np.exp(2j*np.pi*j/m)))<1e-12
            count+=1
    return count


def finite_memory():
    count=0
    for f in product((0,1), repeat=4):
        for x in range(4):
            def move(i):
                return (2*i+f[i])%4
            for _ in range(4):
                x=move(x)
            first=x
            for _ in range(24):
                x=move(x)
            assert first==x
            count+=1
    return count


def packets():
    # Model Gaussian with frequency-dependent chirp, not the saddle in (97.3).
    rng=np.random.default_rng(108)
    count=0
    for N in (128,512,2048):
        T=np.log(N)
        j=np.arange(-int(7*np.sqrt(N)),int(7*np.sqrt(N))+1)
        for word in (np.ones(len(j)),(-1.)**j,rng.choice([-1.,1.],size=len(j)),
                     np.array([(-1.)**(int(i+N).bit_count()) for i in j])):
            omegas=np.linspace(-.19,.19,241)
            def terms(o):
                return word*np.exp(1j*o*j-(1+1j*(T+o))*j**2/(2*N))
            o=max(omegas,key=lambda s:abs(terms(s).sum()))
            z=terms(o)
            deriv=1j*j-1j*j*j/(2*N)
            eps=1e-6
            assert abs(((terms(o+eps)-terms(o-eps))/(2*eps)-deriv*z).sum())<1e-5
            l=1j*T/N
            err=abs(np.sum(z*(np.exp(l*j)-1-l*j)))
            assert err<=np.sum(abs(z)*(abs(l)*j)**2)/2+1e-12
            assert np.sum(abs(z)*(1/np.sqrt(N)+abs(j)/N)) < 5
            count+=1
    return count


def two_disks():
    # Complex masses can cancel inside a disk. Sylvester reduces to dimension 4.
    def v(w):
        return np.array([1,w/3,(w/3)**2,(w/3)**3])
    def outer(w):
        return np.outer(v(w),v(w))
    w=.3+1.4j
    m=.6+.2j
    base=m*outer(w)
    target=np.linalg.det(np.eye(4)+base+base.conjugate())
    last=1
    for T in (8,16,32,64,128):
        b=T*T
        u=w+1j/(b*T)
        A=(m-b)*outer(w)+b*outer(u)
        actual=np.linalg.det(np.eye(4)+A+A.conjugate())
        err=abs(actual-target)
        assert err<last and T*err<10
        last=err
    return 5


def smooth_cost():
    import mpmath as mp
    mp.mp.dps=75
    k=mp.mpf('.25')
    b=lambda v:v/3+mp.sqrt(v)
    ell=lambda v:2+mp.sin(mp.log(v))
    # Toy analytic chart J,P. Enforce H=H'=0 at an exact prescribed N.
    count=0
    for v in map(mp.mpf,('16','37','80','167')):
        N=mp.exp(v)
        bp=mp.diff(b,v)
        bpp=mp.diff(b,v,2)
        d=ell(v)+mp.diff(ell,v)
        dp=mp.diff(ell,v)+mp.diff(ell,v,2)
        for coeff in map(mp.mpf,('0','0.3','1')):
            x0=lambda T:b(v)/T
            Jx=lambda T:1+coeff*x0(T)
            a=lambda T:2*Jx(T)*bp/(k*d)
            T=mp.findroot(lambda T:T+mp.log(a(T))-2*mp.log(T)-v,v+2*mp.log(v))
            x=lambda u:b(mp.log(u))/T
            q=mp.exp(T)
            C=x0(T)+coeff*x0(T)**2/2-k*a(T)*ell(v)/(2*T)
            H=lambda u:2*q/(k*T)*(x(u)+coeff*x(u)**2/2-C)-u*ell(mp.log(u))
            phase=lambda u:q*(x(u)**2-3*x(u))
            H2=2*q/(k*T**2*N**2)*(coeff*bp**2/T+Jx(T)*(bpp-bp))-dp/N
            omega=k*(2*x0(T)-3)*d/(2*Jx(T))
            assert abs(H(N)/N)<mp.mpf('1e-50')
            assert abs(mp.diff(lambda z:H(N*z)/N,mp.mpf(1)))<mp.mpf('1e-50')
            assert abs(mp.diff(lambda z:H(N*z)/N,mp.mpf(1),2)-H2*N)<mp.mpf('1e-50') and H2<0
            assert abs(mp.diff(lambda z:phase(N*z)/(N*T),mp.mpf(1))-omega)<mp.mpf('1e-50')
            count+=1
    for m in (1,3,7):
        f=np.linspace(0,100,500)
        u=.63+.1*np.cos(f)
        if m>1:
            u[::m]=-.4
        v=np.convolve(u,np.ones(m)/m,'valid')
        assert v.min()>.15
        g=np.square(np.sinc(np.arange(-50,51)/12))
        assert np.dot(v[:len(g)],g)>.15*g.sum()
    return count


if __name__=="__main__":
    print("Fourier words",periodic(),"memory",finite_memory(),
          "Gaussian examples",packets(),"two disks",two_disks())
    print("smooth cost identities",smooth_cost())
