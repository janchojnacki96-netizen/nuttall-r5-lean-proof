"""Scalar certificate for suppressing all lambda>=3 on a common bent contour.
Uses mpmath interval arithmetic (not a certificate of the matrix RHP).
The first two normalized rates are 1 and 2. kappa_* is bracketed by the
scalar certificate in PR 245. This script encloses the entire bracket.
"""
from mpmath import iv
from collections import deque
iv.dps=55
I=iv.mpf; Z=iv.mpc
R=lambda n,d=1: I(n)/I(d)
k=I(['3.0615287589','3.0615287590'])
a=iv.sqrt((k-2+2*iv.sqrt(k*k-k+1))/6)
b=iv.sqrt(2-k+2*a*a); rr=iv.sqrt(a*a+b*b); q=b/(rr+a)
# Candidate rational centre, checked on the entire kappa interval.
w0=Z(I('1.13936656027'),I('1.12060032772')); r=R(1,10**8)
w=Z(w0.real+I([-r.b,r.b]),w0.imag+I([-r.b,r.b]))
D=Z(R(-85845,10000),R(64918,10000))
def P(w): return 3*w**4/4+(2-k)*w**2+2*a*b*b*w+k*k/4
def dP(w): return 3*w**3+2*(2-k)*w+2*a*b*b
eta=abs(1-dP(w)/D); offset=abs(P(w0)/D)
assert eta.b<1 and (offset+eta*r).b<r.a
x=w.real; ys=w.imag
assert (x-a).a>0 and (x-ys).a>0 and (x*x-ys*ys).a>R(42,1000)
d=x-a; DD=d**2+b**2-ys**2
tr=iv.sqrt((DD+iv.sqrt(DD**2+4*d**2*ys**2))/2)
T=Z(tr,d*ys/tr)
# The squared equation has both signs: reject the minus branch.
assert abs((w+a)*T+w*w/2).a>1
X=R(6,5); y0=R(3,5)
assert x.b<X.a and y0.b<x.a and x.a>b.b
# Right-sheet formula with interval squares.
def phi(x,y):
    d=x-a; dd=d**2+b**2-y**2
    tt=(dd+iv.sqrt(dd**2+4*d**2*y**2))/2
    if not tt.a>0: return None
    u=iv.sqrt(tt); v=d*y/u
    vr=(d+u)/b; vi=(y+v)/b
    return (x+a)*u-y*v+(2-k)*iv.ln(vr**2+vi**2)/2+k*iv.ln(((vr-q)**2+vi**2)/((1+q*vr)**2+(q*vi)**2))/2
# All lambda>=3, i.e. delta>=2/3, are bounded by S_{2/3}
# on the vertical segments before the diagonal, Re(w^2)>=0.
def phase3(x,y):
    f=phi(x,y)
    return None if f is None else f-R(2,3)*(x**2-y**2)
def verify_segment(x,left,right,target):
    todo=deque([(R(0),R(1),0)]); n=0; dep=0; worst=I('-inf')
    while todo:
        l,h,depth=todo.pop(); Y=left+(right-left)*I([l.a,h.b])
        f=phase3(x,Y)
        if f is not None and f.b<target.a:
            n+=1;dep=max(dep,depth)
            if f.b>worst:worst=f.b
        else:
            assert depth<28,(l,h,f)
            mid=(l+h)/2;todo.append((mid,h,depth+1));todo.append((l,mid,depth+1))
    return n,dep,worst
old=phase3(x,R(6,5))
assert old.a>R(8,1000)
print('failure of old vertical for lambda=3 at y=1.2',old)
threshold=R(-5,10000)
print('saddle box',w,'contraction',eta,'offset',offset)
print('Re saddle^2',x*x-ys*ys)
print('central vertical',verify_segment(X,R(0),y0,threshold))
print('outer vertical up to x',verify_segment(x,y0,x,threshold))
# phi increases with x for x>a, y=y0, so bound the horizontal connector.
horizontal=phi(X,y0)-R(2,3)*(x**2-y0**2)
assert horizontal.b<threshold.a
print('horizontal upper',horizontal.b)
# At w=x+ix, use phi directly, all lambda have identical real phase.
# Interval evaluation loses correlations only negligibly.
end=phi(x,x); assert end.b<threshold.a
print('start of diagonal, Re phi',end)
# Uniform analytic diagonal-tail constants: see derivation in response.
# A=a/b>=.99, d=(x-a)/b>=.096. For A in [.99,1.1],
# Dtail/a^2 >= ((2*A^2-1)*(A+.096)-A)/(A^2*(2*A+.096)).
# numerator increasing in A (derivative 6*A^2-2+4*A*.096>0);
# denominator increasing. For A>=1.1 use 1-1/A^2.
Amin=R(99,100); Amax=R(11,10); dmin=R(96,1000)
assert (a/b).a>Amin.b and ((x-a)/b).a>dmin.b
num=(2*Amin**2-1)*(Amin+dmin)-Amin
den=Amax**2*(2*Amax+dmin)
assert (num/den).a>R(1,100)
assert (1-1/Amax**2).a>R(1,100)
print('uniform diagonal Dtail/a^2 >= 0.01; lower bound on compact interval:',num/den)
print('PASS: all lambda>=3 have scalar phase < -0.0005 on the critical bent contour, with logarithmic decay on diagonal tails.')
