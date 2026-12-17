"""Exact Taylor identities and rational interval bounds. Last check is numerical."""
import sympy as s
import mpmath as mp
from verify_alfa_lxxxii import P,log

if not __debug__:
    raise RuntimeError("Run without -O")


def identities():
    x,y,k,z,B,c,L,h = s.symbols("x y k z B c L h")
    # critical substitution P=1/(1-k)
    N = s.series((1-(1-y)**(1-k))/(1-k)-s.asin(y),y,0,4).removeO()
    assert s.simplify(N-k*y**2/2-(k*(1+k)-1)*y**3/6)==0
    Y = s.series(1-(1-x)**(1/k),x,0,3).removeO()
    r2=(5*k**2-k-2)/(12*k**2)
    assert s.simplify(s.expand(N.subs(y,Y)/Y).cancel().series(x,0,3).removeO()-x/2-r2*x**2)==0
    # z=1/W, h=log W, L=log 2, c=D+log 2
    a=(B-1)*h+c
    w1=L-h-a*z
    rhs=w1+B*(h+z*(L-h))+c-L
    assert s.expand(rhs-a-z*((1-2*B)*h+B*L-c))==0
    assert s.expand((1-2*B)*h-h).subs(B,2)==-4*h


def enclosures():
    k=1-1/P
    r2=(5*k**2-k-2)/(12*k**2)
    D0=1+log(k/2)+4*r2
    assert r2.inside("-1.074855687","-1.074855686")
    assert D0.inside("-5.004875462","-5.004875461")
    print("PASS exact Taylor coefficients, rational bounds on r2 and D0")


def compare():
    mp.mp.dps=90
    k=1-2/mp.pi
    r2=(5*k*k-k-2)/(12*k*k)
    D0=1+mp.log(k/2)+4*r2
    for W in (64,128,512,4096,10**6):
        h=mp.log(W)
        def eq(A):
            logn=W+mp.log(2/A)
            return A-logn-2*mp.log(logn)-D0
        A=mp.findroot(eq,W)
        S=mp.findroot(lambda x:x-W-mp.log(k)-mp.log(x)-1,W)
        X=(1-2/A)**(1/k)
        y=1-X
        R=(mp.acos(y)-mp.pi/2*X**(1-k))/(mp.sqrt(1-y*y)*mp.atanh(y))
        gap=(R-1/S)*W**3/h
        print("W",W,"scaled continuous gap",mp.nstr(gap,10))
        if W>=4096:
            assert 0<gap<10
    assert abs(gap-4)<1.5


def critical_saddles():
    import numpy as np
    from check_alfa_lxxxix_xc import model
    k=1-2/np.pi
    count=0
    worst=0
    for L in (400.,1600.,6400.):
        for C in (0.,1/np.log(L),2/np.log(L)):
            for theta in (0.,.04,.5):
                coarse=model(k,L,C,theta,256)
                dense=model(k,L,C,theta,512)
                for x in (2/L,.003,.006):
                    error,action=dense(x)
                    assert abs(action-coarse(x)[1]) < 2e-13
                    assert error < 200/L
                    worst=max(worst,error*L)
                    count+=1
    print("PASS",count,"critical saddles, max L*error",float(worst))


if __name__=="__main__":
    identities()
    enclosures()
    compare()
    critical_saddles()
