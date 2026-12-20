#!/usr/bin/env python3
"""S03/R: B60 modulus, winding number and FULL-DISK Gamma residual.
Self-contained coefficients, rational fixed-point intervals, verified Legendre-root
brackets and mpmath.iv outward-rounded complex quadrature.
Preconditions: earlier verified fixed-eta analytic Gamma representation,
sector geometry and infinite higher-theta tail estimates.
Does NOT certify nonlinear inverse or all Hankel minors.
"""
#!/usr/bin/env python3
"""S03/R — new interval [5/4,41/32], first failing threshold, r<=100, full theta.
Pure Python 3; integer intervals and exact rational inequalities.
Assumes the analytically justified fixed-eta Gamma representation and
sector bounds. No time mesh, Lean, Codex, CI, Work, or repo changes.
"""
import sys
from fractions import Fraction as F
from math import factorial, isqrt
sys.set_int_max_str_digits(0)
K=120;NW=60;SC=10**95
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

def build_B50(center):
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
print('BUILD_SIGNED_B60',flush=True)
B,x,u,kappa,T=build_B50(CEN)
print('SIGNED_B60_READY',flush=True)

# Outer Cauchy/geometry check inherited from fixed-eta Gamma chart.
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
assert F(21,20)**120<400
V=F(7,10);amp=F(51,50);DD=F(240)
MGF=V**(-120)*(1+2*amp*120/(DD*V)+amp**2*120*121/(DD**2*V**2))
assert 400*MGF<5*10**21
assert sum(F(max(abs(z.lo),abs(z.hi)),SC)*F(1,5)**i for i,z in enumerate(B.c))<200
# |Bfull-P120|<10**22+200 on outer disc, conditional on fixed-eta sector lemmas.

Z=F(0);O=F(1);RB=F(3,20);OUT=F(1,5);K=120
coeffs=[(z.lo,z.hi) for z in B.c]
SC=10**95;S2=10**35

def floor(v):return v.numerator//v.denominator
def ceil(v):return -floor(-v)
class I2:
 __slots__=('a','b')
 def __init__(self,a,b):self.a=a;self.b=b
 def __add__(a,b):return I2(a.a+b.a,a.b+b.b)
 def __sub__(a,b):return I2(a.a-b.b,a.b-b.a)
 def __neg__(a):return I2(-a.b,-a.a)
 def __mul__(a,b):
  p=(a.a*b.a,a.a*b.b,a.b*b.a,a.b*b.b)
  return I2(min(p)//S2, -(-max(p)//S2))
 def inv(a):
  assert a.a>0 or a.b<0
  if a.b<0:return -(-a).inv()
  return I2(S2*S2//a.b,-(-S2*S2//a.a))
 def __truediv__(a,b):return a*b.inv()
 def pos(a):return a.a>0
 def neg(a):return a.b<0
 def lowabs(a):
  if a.a<=0<=a.b:return 0
  return min(abs(a.a),abs(a.b))

def interval(v):
 v=F(v);return I2(floor(v*S2),ceil(v*S2))
coefs=[I2(z[0]//(SC//S2),ceil(F(z[1],SC//S2))) for z in coeffs]
D=Z;D2=Z;v=O
for n,(aa,bb) in enumerate(coeffs):
 if n:v*=RB
 if n:
  D+=n*F(max(abs(aa),abs(bb)),SC)*v
  D2+=n*n*F(max(abs(aa),abs(bb)),SC)*v
Ngrid=512
print('D/angular',float(D/Ngrid),'D2',float(D2),flush=True)
assert D/Ngrid<F(3,20)
assert D2<15000
Mout=F(46000000)
q=RB/OUT
tail=Mout*q**(K+1)/(1-q)
print('tail',float(tail),flush=True)
assert tail<F(1,5*10**6)
points=[]; min_sq=None
for sign in (1,-1):
 for k in range(-Ngrid,Ngrid):
  vv=F(2*k+1,2*Ngrid)
  xx=interval(sign*RB*(1-vv*vv)/(1+vv*vv))
  yy=interval(sign*RB*2*vv/(1+vv*vv))
  re=im=I2(0,0)
  for z in reversed(coefs):
   re,im=z+xx*re-yy*im,yy*re+xx*im
  ss=re.lowabs()**2+im.lowabs()**2
  if min_sq is None or ss<min_sq:min_sq=ss
  points.append((re,im))
print('node minimal',float(F(min_sq,S2*S2))**.5,flush=True)
assert min_sq>(F(24,25)*S2)**2
winding=0;crossings=0
for i,p1 in enumerate(points):
 p2=points[(i+1)%len(points)]
 y1,y2=p1[1],p2[1]
 if y1.pos() and y2.neg():direction=-1
 elif y1.neg() and y2.pos():direction=1
 elif y1.pos()==y2.pos() and y1.neg()==y2.neg():continue
 else:raise AssertionError('ambiguous imag signs '+str(i))
 lam=(-y1)/(y2-y1)
 xcross=p1[0]+lam*(p2[0]-p1[0])
 if xcross.pos():winding+=direction;crossings+=1
 elif not xcross.neg():raise AssertionError('ambiguous ray crossing '+str(i))
print('winding',winding,'crossings',crossings,flush=True)
assert winding==0 and crossings==2
assert F(24,25)**2-F(3,20)**2>F(47,50)**2
min_bound=F(47,50)-D2/(2*Ngrid**2)-tail
print('min bound',float(min_bound),flush=True)
assert min_bound>F(23,25)
print('STRICT B60 modulus and winding verified',flush=True)

import sys,time
from fractions import Fraction as F
from math import factorial
from mpmath import iv,mp
from scipy.special import roots_legendre
import numpy as np
mp.dps=95;iv.dps=85
N=60
FSC=10**65

def legendre_fr(n,x):
 p0=F(1);p1=x
 for k in range(1,n):
  p2=((2*k+1)*x*p1-k*p0)/(k+1)
  p0,p1=p1,p2
 return p1

def legendre_iv(n,x):
 p0=iv.mpf(1);p1=x
 for k in range(1,n):
  p2=((2*k+1)*x*p1-k*p0)/(k+1)
  p0,p1=p1,p2
 return p1

def fr_decimal(z):
 assert FSC%z.denominator==0
 z=int(z.numerator*(FSC//z.denominator))
 sign='-' if z<0 else ''
 z=abs(z)
 return sign+str(z//FSC)+'.'+str(z%FSC).zfill(65)

starts,_=roots_legendre(N)
roots=[]
brackets=[]
now=time.monotonic()
for i,t in enumerate(starts):
 a=mp.findroot(lambda x: mp.legendre(N,x),(mp.mpf(str(t))-mp.mpf('.000001'),mp.mpf(str(t))+mp.mpf('.000001')))
 cen=int(mp.floor(a*FSC))
 lo=F(cen-2,FSC); hi=F(cen+3,FSC)
 brackets.append((lo,hi))
 assert legendre_fr(N,lo)*legendre_fr(N,hi)<0
 b=iv.mpf([fr_decimal(lo),fr_decimal(hi)])
 pp=legendre_iv(N-1,b)
 w=2*(1-b*b)/(N*N*pp*pp)
 assert w.a>0
 roots.append((b,w))
assert len(brackets)==N and -1<brackets[0][0] and brackets[-1][1]<1
assert all(x[1]<y[0] for x,y in zip(brackets,brackets[1:]))
print('ROOTS DONE',time.monotonic()-now,flush=True)
weightsum=sum(w for b,w in roots)
assert weightsum.a<2 and weightsum.b>2
fact=iv.mpf(factorial(119))
def Qval(T,Y):
 u=T**(iv.mpf(3)/2);x=iv.pi*iv.exp(4*u)
 theta=1/(4*u);kappa=iv.mpf(1)/2+theta/6
 Hamp=2/(2-3/x);q=1/(x+119*kappa)
 w=q*Y;ell=iv.ln(1+w);aa=theta*ell
 J=3*(iv.exp(iv.mpf(2)/3*iv.ln(1+aa))-1)/(2*aa)
 FF=ell/w*J
 return (1+aa)**(-iv.mpf(1)/3)*(1+w)**(iv.mpf(1)/4)*(1+Hamp*w)*FF**119*iv.exp(119*kappa*w)

def gl_integral(T):
 u=T**(iv.mpf(3)/2);x=iv.pi*iv.exp(4*u)
 theta=1/(4*u);kappa=iv.mpf(1)/2+theta/6
 Hamp=2/(2-3/x);q=1/(x+119*kappa)
 ans=iv.mpc(0)
 for k in range(16):
  for b,wt in roots:
   Y=20*k+10+10*b
   w=q*Y;ell=iv.ln(1+w);aa=theta*ell
   J=3*(iv.exp(iv.mpf(2)/3*iv.ln(1+aa))-1)/(2*aa)
   FF=ell/w*J
   Q=(1+aa)**(-iv.mpf(1)/3)*(1+w)**(iv.mpf(1)/4)*(1+Hamp*w)*FF**119*iv.exp(119*kappa*w)
   ans += 10*wt*Y**119*iv.exp(-Y)/fact *Q
 return ans


import pickle
from mpmath import mp
from fractions import Fraction as F
K=120; CEN=F(159,128);RB=F(3,20);OUT=F(1,5);SSCALE=10**95
coeff_data=coeffs
def scaled_decimal(n):
 sign='-' if n<0 else ''
 n=abs(int(n))
 return sign+str(n//SSCALE)+'.'+str(n%SSCALE).zfill(95)
coeff=[iv.mpf([scaled_decimal(a),scaled_decimal(b)]) for a,b in coeff_data]
assert len(coeff)==K+1

def polynomial(h):
 p=iv.mpc(0)
 for a in reversed(coeff):p=p*h+a
 return p

def nodeomega(j,N):
 ang=(2*iv.pi*j)/N
 return iv.mpc(iv.cos(ang),iv.sin(ang))

def boundabs(z):
 # Upper bound by |Re|+|Im|, avoids unsafe rounded sqrt.
 a,b=z.real,z.imag
 absre=max(abs(a.a),abs(a.b));absim=max(abs(b.a),abs(b.b))
 return absre+absim

NFFT=256
print('LOOP N',NFFT,flush=True)
start=time.monotonic()
R=iv.mpf(3)/20;C=iv.mpf(159)/128
vals=[];omegas=[]
for j in range(NFFT):
 omega=nodeomega(j,NFFT)
 T=iv.mpc(C,0)+R*omega
 qsum=gl_integral(T)
 p=polynomial(R*omega)
 vals.append(qsum-p)
 omegas.append(omega)
 if j%16==0:
  print('SAMPLE',j,'SEC',round(time.monotonic()-start,1),'ABS_BOUND',boundabs(qsum-p),flush=True)
# Sum of absolute Fourier coefficients using interval enclosure.
pows=[iv.mpc(1) for i in range(NFFT)]
conj_omega=[iv.mpc(w.real,-w.imag) for w in omegas]
Dnorm=iv.mpf(0)
first=[]
for k in range(NFFT):
 s=iv.mpc(0)
 for j in range(NFFT):s+=vals[j]*pows[j]
 s/=NFFT
 m=boundabs(s)
 Dnorm+=m
 if k<6:first.append(m)
 for j in range(NFFT):pows[j]*=conj_omega[j]
 if k%32==0:print('COEF',k,'SECS',round(time.monotonic()-start,1),flush=True)
print('DFT first',first,flush=True)
print('DFT l1 upper',Dnorm,flush=True)
# Equal-spaced-point DFT aliasing for an analytic f on |T-c|<=OUT.
# M=1e20 + 200, q=3/4, two Cauchy tails.
q=F(3,4);M=10**22+200
alias=F(2*M)*q**NFFT/(1-q)
# Independent far tail Y>=320, plus 16 GL60 cell errors.
n=60
glcell=F(11,4)**168 * 20 * F(factorial(n)**4,(2*n+1)*factorial(2*n)**2) * F(2,3)**(2*n)
errorsamp=F(1,10**9)+16*glcell + F(1,10**200)
nodeerror=NFFT*errorsamp
# Remainder of exact B60 Taylor after degree K=120.
modtail=F(46_000_000)*q**(K+1)/(1-q)
print('GLcell',float(glcell),'ALIAS',float(alias),'NODEERROR',float(nodeerror),'MODELTAYLOR',float(modtail),flush=True)
# Directed interval decision.
total=Dnorm+iv.mpf(nodeerror.numerator)/nodeerror.denominator +iv.mpf(alias.numerator)/alias.denominator +iv.mpf(modtail.numerator)/modtail.denominator
print('FULL B_MINUS_B60 UNIFORM:',total,flush=True)
assert total.b < iv.mpf(1)/500_000
print('PASS UNIFORM_B_MINUS_B60_LT_2e-6',flush=True)
print('COMPLETED',round(time.monotonic()-start,2),flush=True)
