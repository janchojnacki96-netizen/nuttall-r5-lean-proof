#!/usr/bin/env python3
"""S03: full theta, alpha=3/2, m=120 on [19/16,83/64], all j<=100.

Independent exact coefficient and rational complex arc enclosure.
Analytic input: the previously replayed fixed-eta Gamma representation and
verify_s03_b60_gamma_disk.py, namely |B_full-B60|<1/500000 and |B60|>23/25
on the closed disk of radius 3/20 centered at 159/128.
Run with python3 -I -B. No cache or additional dependency.
"""
import sys
from fractions import Fraction as F
from math import factorial, isqrt
sys.set_int_max_str_digits(0)
K=210;NW=60;SC=10**95
Z=F(0);O=F(1)
class I:
    def __init__(self,a,b=None,raw=False):
        if raw:self.lo,self.hi=a,b
        else:
            a=F(a);b=a if b is None else F(b)
            self.lo=a.numerator*SC//a.denominator
            self.hi=-(-b.numerator*SC//b.denominator)
    def __add__(a,b):
        b=iv(b);return I(a.lo+b.lo,a.hi+b.hi,True)
    __radd__=__add__
    def __neg__(a):return I(-a.hi,-a.lo,True)
    def __sub__(a,b):return a+-iv(b)
    def __rsub__(a,b):return iv(b)+-a
    def __mul__(a,b):
        b=iv(b);p=(a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi)
        return I(min(p)//SC,-(-max(p)//SC),True)
    __rmul__=__mul__
    def inv(a):
        assert a.lo>0 or a.hi<0
        if a.hi<0:return -(-a).inv()
        return I(SC**2//a.hi,-(-SC**2//a.lo),True)
    def __truediv__(a,b):return a*iv(b).inv()
    def __rtruediv__(a,b):return iv(b)*a.inv()
    def times(a,r):
        r=F(r);p=r.numerator;d=r.denominator
        if p>=0:return I(a.lo*p//d,-(-a.hi*p//d),True)
        return I(a.hi*p//d,-(-a.lo*p//d),True)

def iv(z):return z if isinstance(z,I) else I(z)

class PS:
    def __init__(self,z):
        if isinstance(z,PS):self.c=z.c[:]
        elif isinstance(z,list):self.c=([iv(v) for v in z]+[I(0)]*max(0,K+1-len(z)))[:K+1]
        else:self.c=[iv(z)]+[I(0)]*K
    def __add__(a,b):
        b=PS(b);return PS([a.c[n]+b.c[n] for n in range(K+1)])
    __radd__=__add__
    def __neg__(a):return PS([-v for v in a.c])
    def __sub__(a,b):return a+-PS(b)
    def __rsub__(a,b):return PS(b)+-a
    def __mul__(a,b):
        b=PS(b);o=[]
        for n in range(K+1):
            v=I(0)
            for k in range(n+1):
                x,y=a.c[k],b.c[n-k]
                if (x.lo==x.hi==0 or y.lo==y.hi==0):continue
                v=v+x*y
            o.append(v)
        return PS(o)
    __rmul__=__mul__
    def div(a,b):return a*PS(b).inv()
    def inv(a):
        o=[a.c[0].inv()]
        for n in range(1,K+1):
            v=I(0)
            for k in range(1,n+1):v=v+a.c[k]*o[n-k]
            o.append(-v*o[0])
        return PS(o)
    def __truediv__(a,b):return a*PS(b).inv()
    def __rtruediv__(a,b):return PS(b)*a.inv()
    def times(a,r):return PS([v.times(r) for v in a.c])
    def exp0(a):
        assert a.c[0].lo==a.c[0].hi==0
        o=[I(1)]
        for n in range(1,K+1):
            v=I(0)
            for k in range(1,n+1):v=v+a.c[k].times(k)*o[n-k]
            o.append(v.times(F(1,n)))
        return PS(o)
    def log0(a):
        o=[I(0)];inv0=a.c[0].inv()
        for n in range(1,K+1):
            v=a.c[n].times(n)
            for k in range(1,n):v=v-o[k].times(k)*a.c[n-k]
            o.append(v.times(F(1,n))*inv0)
        return PS(o)
    def der(a,n=1):
        v=a.c[:]
        for _ in range(n):v=[v[i+1].times(i+1) for i in range(K)]+[I(0)]
        return PS(v)

def atan(n,d):return sum((F((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(n)),Z)
pi_lo=16*atan(62,5)-4*atan(63,239)
pi_hi=16*atan(63,5)-4*atan(62,239)

def logdata(n):
    lw=[Z]+[F((-1)**(j+1),j) for j in range(1,n+1)]
    r=[F((-1)**j,j+1) for j in range(n+1)]
    J=[O];a=O
    for j in range(1,n+1):
        a*=(-F(1,3)-(j-1))/j;J.append(a/(j+1))
    def slog(v):
        z=[Z]*(n+1)
        for j in range(1,n+1):z[j]=v[j]-sum((F(k,j)*z[k]*v[j-k] for k in range(1,j)),Z)
        return z
    lr,lj=slog(r),slog(J)
    wp=[[Z]*(n+1) for _ in range(n+1)];wp[0][0]=O
    for j in range(1,n+1):
        for k in range(j,n+1):wp[j][k]=sum((wp[j-1][m]*lw[k-m] for m in range(k+1)),Z)
    return lw,lr,lj,wp
lw,lr,lj,wp=logdata(NW)

def build_B60(center):
    base=isqrt(center.numerator*SC*SC//center.denominator)
    sq=I(base,base+1,True)
    sqcoeff=[sq];c=O
    for n in range(1,K+1):
        c*= (F(1,2)-(n-1))/n/center
        sqcoeff.append(sq.times(c))
    T=PS([I(center),I(1)])
    u=T*PS(sqcoeff)
    v= sq.times(center*4)
    term=I(1);ss=I(1)
    for n in range(1,185):term=(term*v).times(F(1,n));ss=ss+term
    term185=(term*v).times(F(1,185))
    exp_tail=term185/(1-v/I(186))
    x0=I(pi_lo,pi_hi)*I(ss.lo,ss.hi+exp_tail.hi,True)
    x=PS(x0)*PS([I(0)]+[c.times(4) for c in u.c[1:]]).exp0()
    theta=1/(u.times(4));kappa=PS(F(1,2))+theta.times(F(1,6))
    H=2/(2-3/x);q=1/(x+119*kappa)
    tp=[PS(1)];hp=[PS(1)]
    for m in range(1,NW+1):tp.append(tp[-1]*theta);hp.append(hp[-1]*H)
    d=[PS(0)]*(NW+1)
    for n in range(1,NW+1):
        if n==1:d[n]=PS(F(1,4))+H-theta.times(F(1,3));continue
        v=PS(119*lr[n]+lw[n]/4)+hp[n].times(F((-1)**(n+1),n))
        for m in range(1,n+1):
            term=(119*lj[m]-F(1,3)*F((-1)**(m+1),m))*wp[m][n]
            if term:v=v+tp[m].times(term)
        d[n]=v
    c=[PS(1)]
    for n in range(1,NW+1):
        v=PS(0)
        for j in range(1,n+1):v=v+d[j]*c[n-j]*j
        c.append(v.times(F(1,n)))
    B=PS(1);qq=PS(1)
    for n in range(1,NW+1):
        qq=qq*q*(119+n)
        B=B+c[n]*qq
    return B,x,u,kappa,T

def positive_major(theta,H,D):
    ds=[Z]*(NW+1)
    for n in range(1,NW+1):
        p={(0,0):119*lr[n]+lw[n]/4,(0,n):F((-1)**(n+1),n)}
        for m in range(1,n+1):
            k=(m,0)
            p[k]=p.get(k,Z)+(119*lj[m]-F(1,3)*F((-1)**(m+1),m))*wp[m][n]
        if n==1:p[(0,0)]+=F(119,2);p[(1,0)]+=F(119,6)
        ds[n]=sum((abs(v)*theta**i*H**j for (i,j),v in p.items()),Z)
    cm=[O]
    for n in range(1,NW+1):cm.append(sum((F(k,n)*ds[k]*cm[n-k] for k in range(1,n+1)),Z))
    ris=1;answer=O
    for n in range(1,NW+1):
        ris*=119+n
        answer+=cm[n]*ris/D**n
    return answer

def realpart_certificate(B,r,outerM,Ngrid=32):
    mid=[F(z.lo+z.hi,2*SC) for z in B.c]
    rad=[F(z.hi-z.lo,2*SC) for z in B.c]
    D=sum((k*(abs(mid[k])+rad[k])*r**k for k in range(1,K+1)),Z)
    input_error=sum((rad[k]*r**k for k in range(K+1)),Z)
    tail=F(outerM)*(r/F(1,5))**(K+1)/(1-r/F(1,5))
    low=None
    for sign in (-1,1):
        for k in range(-Ngrid,Ngrid+1):
            v=F(k,Ngrid)
            zr=sign*r*(1-v*v)/(1+v*v)
            zi=sign*r*(2*v)/(1+v*v)
            re=im=Z
            for n in range(K,-1,-1):
                re,im=mid[n]+zr*re-zi*im,zi*re+zr*im
            if low is None or re<low:low=re
    return low, D/F(Ngrid),input_error,tail,low-D/F(Ngrid)-input_error-tail

def exp_lo(v,n=65):
    return sum((v**k/F(factorial(k)) for k in range(n)),Z)

def geometry_x_lower(center,r,s):
    a=center-r
    assert s*s<a
    return pi_lo*exp_lo(4*(a*s-F(3,8)*r*r/s))






# Model coefficients are regenerated here, not loaded from a prior file.
CEN=F(159,128)
from math import comb, prod
def get(z):return F(max(abs(z.lo),abs(z.hi)),SC)
def l1der(z,order,r,known_upto):
 z=z.der(order)
 return sum(get(z.c[n])*r**n for n in range(known_upto+1))
def ff(n,k):return prod(range(n-k+1,n+1)) if k else 1
def tail(M,R,r,start,j):
 q=r/R;N=start
 assert q<1 and N>=j
 return M/R**j*sum(F(comb(j,k)*factorial(k)*ff(N,j-k))*q**(N-j+k)/(1-q)**(k+1) for k in range(j+1))
def bound_deg(z,j,RR,M,outer,degree):
 return l1der(z,j,RR,degree-j)+tail(M,outer,RR,degree+1,j)
def exp_hi(y,N=100):
 assert 0<=y and y<N+1
 sm=sum(y**n/F(factorial(n)) for n in range(N))
 return sm+(y**N/F(factorial(N)))/(1-y/F(N+1))

R=F(33,200); OUT=F(1,5)
assert (CEN+OUT)**3<F(7,4)**2 and 4*exp_hi(F(7))<5000
assert F(1017,1000)**2<CEN-OUT
xlo=pi_lo*sum(((4*((CEN-OUT)*F(1017,1000)-F(3,8)*OUT**2/F(1017,1000)))**n/F(factorial(n)) for n in range(95)),Z)
assert xlo>200
# Bound the optional constant in 60 log(T) as well: |log T|<1.
assert (CEN+OUT)**3<4
assert 1/F(4)/( (CEN-OUT)*F(1017,1000) )<F(1,4)
assert F(1,2)+F(1,24)<F(3,5)
assert 471*2+60+1+120*(119*F(3,5)/200)/(1-119*F(3,5)/200)<2000
def exp_lo(v,n=85):
 return sum(v**k/F(factorial(k)) for k in range(n))
def cos_lo(v):
 return 1-v*v/2+v**4/24-v**6/720
PI_LO=pi_lo
AA=CEN-F(1,5)
XLEFT=PI_LO*exp_lo(4*(AA*F(1017,1000)-F(3,8)*F(133,1000)**2/F(1017,1000)))
XRIGHT=PI_LO*exp_lo(4*((CEN-F(3,20))*F(1041,1000)-F(3,8)*F(1,5)**2/F(1041,1000)))
ANG=6*F(121,100)*F(133,1000)+F(1,50)
assert F(133,1000)**2>F(1,5)**2-F(3,20)**2
assert XLEFT**2+F(119,2)**2+119*XLEFT*cos_lo(ANG)>240**2
assert XRIGHT>270
assert positive_major(F(1,4),F(51,50),F(240))<46_000_000
print("BUILD_SIGNED_B60",flush=True)
B,x,u,kappa,T=build_B60(CEN)
print("SIGNED_B60_READY",flush=True)
Y=x+471*u+60*T.log0()-(1-3/(2*x)).log0()+120*(1+119*kappa/x).log0()
M_B=46_000_000; M_Y=10000  # omitted constant in logs is < 1000
def floor(v):return v.numerator//v.denominator
def ceil(v):return -floor(-v)
def bloat(z,delta):
    n=ceil(delta*SC); return I(z.lo-n,z.hi+n,True)
def lo(z):return z.lo if z.lo>0 else (-z.hi if z.hi<0 else 0)
def normlo(z):return F(isqrt(lo(z[0])**2+lo(z[1])**2),SC)
def normhi(z):return F(isqrt(max(abs(z[0].lo),abs(z[0].hi))**2+max(abs(z[1].lo),abs(z[1].hi))**2)+1,SC)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,k):return a[0]*k,a[1]*k
def ev(v,h):
    re,im=I(0),I(0)
    for a in reversed(v):re,im=a+h[0]*re-h[1]*im,h[1]*re+h[0]*im
    return re,im
Ngrid=1024
def prep(P,M,j):
    pol=P.der(j).c[:K-j+1]
    rest=tail(M,OUT,R,K+1,j)
    # Chord distance <= R/Ngrid from its center. The straight
    # segment stays in the closed disc; use Taylor along that segment.
    d=R/Ngrid
    arc=bound_deg(P,j+1,R,M,OUT,K)*d
    quadratic=bound_deg(P,j+2,R,M,OUT,K)*d*d/2
    return pol,rest,arc,quadratic
BP=[prep(B,M_B,j) for j in range(5)]
YP=[prep(Y,M_Y,j) for j in range(2,5)]
def vals(pre,h):
    centers=[]
    for p,e,a,q in pre:
        z=ev(p,h)
        centers.append(tuple(bloat(v,e) for v in z))
    arcs=[]
    for j, (_,e,a,q) in enumerate(pre):
        err=min(a,normhi(centers[j+1])*R/Ngrid+q) if j+1<len(pre) else a
        arcs.append(tuple(bloat(v,err) for v in centers[j]))
    return centers, arcs
def num(b,y):
    b0,b1,b2,b3,b4=b;y2,y3,y4=y
    b00=mul(b0,b0)
    b01=mul(b0,b1)
    b11=mul(b1,b1)
    b02=mul(b0,b2)
    n=sub(add(mul(y2,b00),b11),b02)
    np=add(add(mul(y3,b00),scale(mul(y2,b01),2)),sub(mul(b1,b2),mul(b0,b3)))
    npp=add(add(mul(y4,b00),scale(mul(y3,b01),4)),add(scale(mul(y2,add(b11,b02)),2),sub(mul(b2,b2),mul(b0,b4))))
    return n,np,npp
def winding(points,tag):
    k=0
    for j,(x1,y1) in enumerate(points):
        x2,y2=points[(j+1)%len(points)]
        assert lo(y1)>0 and lo(y2)>0, (tag,j,'ambiguous node')
        if (y1.lo>0)==(y2.lo>0):continue
        a=-y1/(y2-y1);xc=x1+a*(x2-x1)
        assert lo(xc)>0,(tag,j,'ambiguous ray')
        if xc.lo>0:k+=1 if y1.hi<0 else -1
    assert k==0,(tag,k)
    print('winding',tag,k,flush=True)
Bn=[];Nn=[]
LB=F(1000);LN=F(10**8); LC=F(10**8); GG=Z; BB=Z
for sign in (1,-1):
    for i in range(-Ngrid,Ngrid):
        v=F(2*i+1,2*Ngrid); h=(I(sign*R*(1-v*v)/(1+v*v)),I(sign*R*2*v/(1+v*v)))
        bc,ba=vals(BP,h);yc,ya=vals(YP,h)
        nc=num(bc,yc)[0]; n,np,npp=num(ba,ya)
        # Polygon homotopy is checked below using adjacent arc boxes.
        bl=normlo(ba[0]);nl=normlo(n); assert bl and nl,(i,sign,float(bl),float(nl))
        bhu=normhi(ba[0]); LB=min(LB,bl);LN=min(LN,nl);BB=max(BB,bhu);LC=min(LC,nl/bhu**2)
        GG=max(GG,normhi(npp)/nl+(normhi(np)/nl)**2+2*(normhi(ba[2])/bl+(normhi(ba[1])/bl)**2))
        Bn.append((bc[0],ba[0]));Nn.append((nc,n))
    print('half',sign,*map(float,(LB,LN,LC,GG,BB)),flush=True)
# Adjacent center intervals and the intervening arc lie in the union of the
# two adjacent convex arc boxes. Their intersection contains the common
# true endpoint. Both boxes avoid 0, thus deform the polygon segment
# (or choose the two-segment detour through the common endpoint).
# To use the direct segment for winding, require its endpoint hull avoids 0.
def hull(u,v):return tuple(I(min(a.lo,b.lo),max(a.hi,b.hi),True) for a,b in zip(u,v))
def turn(pairs,tag):
    winding([p for p,a in pairs],tag)
    for j,(p,a) in enumerate(pairs):
        pp,aa=pairs[(j+1)%len(pairs)]
        assert normlo(hull(a,aa))>0,(tag,j,'homotopy hull')
turn(Bn,'B60')
turn(Nn,'curvature numerator')
assert LB>F(3,4)
assert LC>10000
assert GG<10**6
print('CERTIFIED exterior model inputs E1 E2',float(LC),float(GG),flush=True)

# To be run after the B60 curvature enclosure in the same namespace.
# Signed jets; exterior Cauchy controls the first omitted indices.
from fractions import Fraction as F
A=F(7,128); H=F(47,1000); WZ=F(25,4)
assert CEN-A==F(19,16) and CEN+A==F(83,64)
assert all(WZ**(2*j)>=factorial(j) for j in range(100))
s=A+H; r=A+2*H; RB=F(3,20)
assert r<RB<R
MD=F(1,450000)
assert F(1,500000)/(F(23,25)-F(1,500000))<MD
L=Y-B.log0()
CO=L.der(2); AR=L.der(3)/CO; G=CO.log0().der(2); P=CO.inv()
# Upper bound log B derivatives from B_j on the complex disc R.
Bmax=[bound_deg(B,j,R,M_B,OUT,K) for j in range(4)]
Ymax=[bound_deg(Y,j,R,M_Y,OUT,K) for j in range(4)]
logB2=Bmax[2]/LB+(Bmax[1]/LB)**2
logB3=Bmax[3]/LB+3*Bmax[2]*Bmax[1]/LB**2+2*(Bmax[1]/LB)**3
L2max=Ymax[2]+logB2
ARmax=(Ymax[3]+logB3)/LC
def split(P,j,t,M,known):
    return l1der(P,j,t,known-j)+tail(M,R,t,known+1,j)
def logup(y,N=60):
    assert 0<=y<1
    return sum(y**n/F(n) for n in range(1,N+1))+y**(N+1)/(F(N+1)*(1-y))
def loglow(y,N=60):
    assert 0<=y<1
    return sum(y**n/F(n) for n in range(1,N+1))
def d(j,t):
    return F(factorial(j))*MD/RB**j/(1-t/RB)**(j+1)
def plus(t):
    p0,p1,p2=(split(P,j,t,1/LC,K-2) for j in (0,1,2))
    e0=d(2,t)*p0
    assert e0<1
    e1=d(3,t)*p0+d(2,t)*p1
    e2=d(4,t)*p0+2*d(3,t)*p1+d(2,t)*p2
    return e0,e2/(1-e0)+(e1/(1-e0))**2
a0,a2=plus(A);s0,s2=plus(s);r0,r2=plus(r)
Fmix=logup(r0)-2*loglow(s0)+logup(a0)
def W(j):
    return (r**(j+2)-2*s**(j+2)+A**(j+2))/F((j+1)*(j+2))
D_model=sum(get(G.c[j])*W(j) for j in range(K-3))
D_tail=H**2*GG*(r/R)**(K-3)/(1-r/R)
D_total=D_model+D_tail+Fmix
print('MIXED',*map(float,(D_model,D_tail,Fmix,D_total)),flush=True)
assert D_total<F(1,25)
# exp(t) <= 1/(1-t), hence (WZ^2/4)*(exp(D_total)-1) < WZ^2/(4*24).
assert exp_hi(WZ**2/F(4*24))<F(8,5)
def at_left(P,M,known):
    vals=[P.c[j].times((-A)**j) for j in range(known+1)]
    er=tail(M,R,A,known+1,0)
    return F(sum(x.lo for x in vals),SC)-er,F(sum(x.hi for x in vals),SC)+er
Cvar=sum(get(CO.c[j])*A**j for j in range(1,K-1))+tail(L2max,R,A,K-1,0)
Cmin=F(CO.c[0].lo,SC)-Cvar-d(2,A)
assert Cmin>0
ALvar=sum(get(AR.c[j])*A**j for j in range(1,K-2))+tail(ARmax,R,A,K-2,0)
Amax0=F(AR.c[0].hi,SC)+ALvar
Adiff=(d(3,A)+Amax0*d(2,A))/Cmin
amin=F(AR.c[0].lo,SC)-ALvar-Adiff
amax=Amax0+Adiff
cleft=at_left(CO,L2max,K-2)[0]-d(2,A)
al,ah=at_left(AR,ARmax,K-3);al-=Adiff;ah+=Adiff
Gsmall=split(G,0,s,GG,K-4)+s2
print('INVERSE_INPUT',*map(float,(Cmin,cleft,amin,amax,al,ah,Gsmall)),flush=True)
assert 0<amin and Gsmall<amin**2/2
# c'=a c and a'=G imply both 1/sqrt(c), a/sqrt(c) are decreasing.
# -log(1-WZ a/sqrt(c))/a is a positive series in those two decreasing factors.
root=F(isqrt(floor(cleft*10**12)),10**6)
def up(x):return F(ceil(x*10**8),10**8)
def down(x):return F(floor(x*10**8),10**8)
ah,al,amax,Gsmall=up(ah),down(al),up(amax),up(Gsmall)
fl=logup(WZ*ah/root)/al
EX=exp_hi(amax*H+Gsmall*H**2/2)
Omega=Gsmall*H**3/F(6)*EX
Omegap=Gsmall*H**2/2*EX
rad=WZ*ah/root+amax*Omega
print('INVERSE',*map(float,(root,fl,Omega,rad,fl+Omega/(1-rad),Omegap/(1-rad))),flush=True)
assert rad<1 and fl+Omega/(1-rad)<H and Omegap/(1-rad)<1
print('CERTIFIED model E1/E2, exact mixed norm and inverse radius',flush=True)
