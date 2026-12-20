#!/usr/bin/env python3
import sys
from fractions import Fraction as F
from math import factorial,isqrt
sys.set_int_max_str_digits(0)
K=44
NW=25
SC=10**95
ZERO=F(0);ONE=F(1);center=F(47,32);R=F(21,160);RO=F(17,100)

def fl(a,b):return a//b
def ce(a,b):return -((-a)//b)
class I:
 __slots__=('a','b')
 def __init__(self,a,b=None,already=False):
  if already:self.a,self.b=a,b
  else:
   a=F(a); self.a=fl(a.numerator*SC,a.denominator)
   if b is None:b=a
   b=F(b); self.b=ce(b.numerator*SC,b.denominator)
 def __add__(a,b):
  b=toI(b);return I(a.a+b.a,a.b+b.b,True)
 __radd__=__add__
 def __neg__(a):return I(-a.b,-a.a,True)
 def __sub__(a,b):return a+-toI(b)
 def __rsub__(a,b):return toI(b)+-a
 def __mul__(a,b):
  b=toI(b);v=[a.a*b.a,a.a*b.b,a.b*b.a,a.b*b.b]
  return I(fl(min(v),SC),ce(max(v),SC),True)
 __rmul__=__mul__
 def inv(a):
  assert (a.a>0 or a.b<0),('zero division',float(F(a.a,SC)),float(F(a.b,SC)))
  if a.b<0:return (-a).inv().__neg__()
  return I(fl(SC*SC,a.b),ce(SC*SC,a.a),True)
 def __truediv__(a,b):return a*toI(b).inv()
 def __rtruediv__(a,b):return toI(b)*a.inv()
 def divint(a,n):
  assert n>0;return I(fl(a.a,n),ce(a.b,n),True)
 def sf(a,r):
  r=F(r);v=r.numerator;d=r.denominator
  if v>=0:return I(fl(a.a*v,d),ce(a.b*v,d),True)
  return I(fl(a.b*v,d),ce(a.a*v,d),True)
 def upper(a):return F(max(abs(a.a),abs(a.b)),SC)
 def floating(a):return float(F(a.a+a.b,2*SC))
 def __repr__(a):return f'[{float(F(a.a,SC))},{float(F(a.b,SC))}]'
def toI(a):return a if isinstance(a,I) else I(a)
class PS:
 __slots__=('c',)
 def __init__(self,c):
  if isinstance(c,PS):self.c=c.c[:]
  elif isinstance(c,list):self.c=[toI(v) for v in c]+[I(0)]*(K+1-len(c))
  else:self.c=[toI(c)]+[I(0)]*K
 def __add__(a,b):
  b=PS(b);return PS([a.c[i]+b.c[i] for i in range(K+1)])
 __radd__=__add__
 def __neg__(a):return PS([-v for v in a.c])
 def __sub__(a,b):return a+-PS(b)
 def __rsub__(a,b):return PS(b)+-a
 def __mul__(a,b):
  b=PS(b);out=[]
  for n in range(K+1):
   v=I(0)
   for k in range(n+1):
    if (a.c[k].a==0 and a.c[k].b==0) or (b.c[n-k].a==0 and b.c[n-k].b==0):continue
    v=v+a.c[k]*b.c[n-k]
   out.append(v)
  return PS(out)
 __rmul__=__mul__
 def scale(a,r):return PS([v.sf(r) for v in a.c])
 def inv(a):
  out=[a.c[0].inv()]
  for n in range(1,K+1):
   v=I(0)
   for k in range(1,n+1):
    if a.c[k].a==0 and a.c[k].b==0:continue
    v=v+a.c[k]*out[n-k]
   out.append((-v)*out[0])
  return PS(out)
 def __truediv__(a,b):return a*PS(b).inv()
 def __rtruediv__(a,b):return PS(b)*a.inv()
 def exp0(a):
  assert a.c[0].a==0 and a.c[0].b==0
  out=[I(1)]
  for n in range(1,K+1):
   v=I(0)
   for k in range(1,n+1):
    if a.c[k].a==0 and a.c[k].b==0:continue
    v=v+a.c[k].sf(k)*out[n-k]
   out.append(v.divint(n))
  return PS(out)
 def log0(a):
  # logarithmic series, ignoring constant log a(0)
  out=[I(0)]
  inv0=a.c[0].inv()
  for n in range(1,K+1):
   v=a.c[n].sf(n)
   for k in range(1,n):
    v=v-out[k].sf(k)*a.c[n-k]
   out.append((v.divint(n))*inv0)
  return PS(out)
 def der(a,n=1):
  v=a.c[:]
  for _ in range(n):v=[v[i+1].sf(i+1) for i in range(K)]+[I(0)]
  return PS(v)
 def pow(a,n):
  q=PS(1)
  for _ in range(n):q=q*a
  return q
 def l1(a,r,start=0,end=None):
  if end is None:end=K+1
  return sum((a.c[k].upper()*r**k for k in range(start,end)),F(0))

def atan_rat(n,scale):
 return sum((F((-1)**k,(2*k+1)*scale**(2*k+1)) for k in range(n)),F(0))
# atan series alternating: n even lower and n odd upper.
pi_lo=16*atan_rat(62,5)-4*atan_rat(63,239)
pi_hi=16*atan_rat(63,5)-4*atan_rat(62,239)
pi=I(pi_lo,pi_hi)
def positive_exp_lower(v, n=80):
    return sum((v**k/F(factorial(k)) for k in range(n)), F(0))
def geometric_x_lower(a,b,s):
    assert s*s<a
    return pi_lo*positive_exp_lower(4*(a*s-F(3,8)*b*b/s))
assert geometric_x_lower(F(1039,800),F(17,100),F(1139,1000))>1120
assert geometric_x_lower(F(107,80),F(1,10),F(1156,1000))>1500
assert geometric_x_lower(F(21,16),F(1,8),F(1145,1000))>1250
# rigorous t0 sqrt enclosure
num=center.numerator*SC*SC//center.denominator
sl=isqrt(num)
sqrtc=I(sl,sl+1,True)
u0=sqrtc.sf(center)
# exp(4*u0), directed sums and geometric tail; each term directed intervals
v=u0.sf(4); term=I(1);expsum=I(1)
for n in range(1,185):
 term=(term*v).divint(n)
 expsum=expsum+term
# all terms positive; bound remaining using term_{185}/(1-vmax/186)
term185=(term*v).divint(185)
tail=term185/(I(1)-v/I(186))
elo=I(expsum.a,expsum.a,True)
ehi=I(expsum.b+tail.b,expsum.b+tail.b,True)
exp0=I(elo.a,ehi.b,True)
x0=pi*exp0
print('BASE sqrt',sqrtc,'x0',x0,flush=True)
# sqrt series
sqr=[sqrtc];coeff=F(1)
for n in range(1,K+1):
 coeff*=(F(1,2)-(n-1))/n/center
 sqr.append(sqrtc.sf(coeff))
sqrtT=PS(sqr)
T=PS([I(center),I(1)])
u=T*sqrtT
x=PS(x0)*PS([I(0)]+[v.sf(4) for v in u.c[1:]]).exp0()
th=1/(u.scale(4));kappa=PS(F(1,2))+th.scale(F(1,6))
H=2/(2-3/x)
q=1/(x+119*kappa)
# exact rational logs in w
lw=[ZERO]+[F((-1)**(n+1),n) for n in range(1,NW+1)]
r=[F((-1)**n,n+1) for n in range(NW+1)]
J=[ONE];jcoef=ONE
for n in range(1,NW+1):
 jcoef*=(-F(1,3)-(n-1))/n
 J.append(jcoef/F(n+1))
def slog(a):
 z=[ZERO]*(NW+1)
 for n in range(1,NW+1):z[n]=a[n]-sum((F(k,n)*z[k]*a[n-k] for k in range(1,n)),ZERO)
 return z
lr,lj=slog(r),slog(J)
wpowers=[[ZERO]*(NW+1) for _ in range(NW+1)];wpowers[0][0]=ONE
for m in range(1,NW+1):
 for n in range(m,NW+1):wpowers[m][n]=sum(wpowers[m-1][k]*lw[n-k] for k in range(n+1))
print('BUILD d_n, c_n',flush=True)
Hpows=[PS(1)];thpows=[PS(1)]
for m in range(1,NW+1):
 Hpows.append(Hpows[-1]*H)
 thpows.append(thpows[-1]*th)
d=[PS(0)]*(NW+1)
for n in range(1,NW+1):
 if n==1:
  d[n]=PS(F(1,4))+H-th.scale(F(1,3))
  continue
 a=PS(119*lr[n]+lw[n]/4)+Hpows[n].scale(F((-1)**(n+1),n))
 for m in range(1,n+1):
  cc=(119*lj[m]-F(1,3)*F((-1)**(m+1),m))*wpowers[m][n]
  if cc:a=a+thpows[m].scale(cc)
 d[n]=a
c=[PS(1)]
for n in range(1,NW+1):
 acc=PS(0)
 for k in range(1,n+1):acc=acc+d[k]*c[n-k]*k
 c.append(acc.scale(F(1,n)))
print('BUILD B model',flush=True)
B=PS(1);qq=PS(1)
for n in range(1,NW+1):
 qq=qq*q*(119+n)
 B=B+c[n]*qq
print('B0',B.c[0],flush=True)
L=x+471*u+60*T.log0()-(1-3/(2*x)).log0()+120*(1+119*kappa/x).log0()-B.log0()
L2=L.der(2)
G=L2.log0().der(2)
print('G0',G.c[0],flush=True)
Ml=K-4
value=G.l1(R,0,Ml+1)
tailbound=F(2000)*(R/RO)**(Ml+1)/(1-R/RO)
print('G coefficient l1',float(value),'tail bound',float(tailbound),'G bound',float(value+tailbound),flush=True)
print('coeff head',[(k,G.c[k].floating()) for k in range(6)],flush=True)
assert value+tailbound<F(8)
print('PASS_SIGNED_MODEL_G_LT_8')

# -------- One uniform outer-disk majorant for the signed model --------
Njet=4
def ja(c=0):return [F(c)]+[F(0)]*Njet
def jadd(a,b):return [a[k]+b[k] for k in range(Njet+1)]
def jm(a,b):return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(Njet+1)]
def js(a,x):return [x*v for v in a]
def jp(a,n):
 c=ja(1)
 for _ in range(n):c=jm(c,a)
 return c
def jinv(a,den):
 b=[1/den]
 for n in range(1,Njet+1):b.append(sum(a[k]*b[n-k] for k in range(1,n+1))/den)
 return b
def jl(a,base):
 q=[F(0)]*(Njet+1)
 for n in range(1,Njet+1):q[n]=(a[n]+sum(F(k,n)*q[k]*a[n-k] for k in range(1,n)))/base
 return q
def jd(a,n):return factorial(n)*a[n]
tmin,tmax=F(1039,800),F(1311,800)
U0=F(1,1120)
pmax,p1,p2,p3=F(8),F(27,10),F(11,10),F(13,10)
assert pmax*pmax>36*tmax and p1*p1*tmin>9
assert p2*2*tmin*F(1139,1000)>3
assert p3*4*tmin*tmin*F(1139,1000)>9
U=[U0,U0*pmax,U0*(pmax*pmax+p1)/2,
   U0*(pmax**3+3*pmax*p1+p2)/6,
   U0*(pmax**4+6*pmax**2*p1+3*p1**2+4*pmax*p2+p3)/24]
th0=F(9,50);assert th0*4*tmin*F(1139,1000)>1
thjet=[th0];f=F(1)
for n in range(1,Njet+1):
 f*=(F(3,2)+n-1)/n/tmin
 thjet.append(th0*f)
kjet=jadd(ja(F(1,2)),js(thjet,F(1,6)))
Hjet=jinv(js(U,F(3,2)),1-F(3,2)*U0)
Del=js(jm(kjet,U),119)
qjet=jm(U,jinv(Del,1-Del[0]))
# Signed coefficient polynomials of log Q(w), converted to positive jets only now
polys=[{} for _ in range(NW+1)]
for n in range(1,NW+1):
 pol={(0,0):119*lr[n]+lw[n]/4,(0,n):F((-1)**(n+1),n)}
 for m in range(1,n+1):
  val=(119*lj[m]-F(1,3)*F((-1)**(m+1),m))*wpowers[m][n]
  pol[(m,0)]=pol.get((m,0),F(0))+val
 if n==1:
  pol[(0,0)]+=F(119,2)
  pol[(1,0)]+=F(119,6)
 polys[n]={k:v for k,v in pol.items() if v}
thpow=[ja(1)];Hpow=[ja(1)]
for n in range(1,NW+1):
 thpow.append(jm(thpow[-1],thjet))
 Hpow.append(jm(Hpow[-1],Hjet))
DJ=[ja() for _ in range(NW+1)]
for n in range(1,NW+1):
 d=ja()
 for (i,j),v in polys[n].items():d=jadd(d,js(jm(thpow[i],Hpow[j]),abs(v)))
 DJ[n]=d
CJ=[ja(1)]
for n in range(1,NW+1):
 v=ja()
 for k in range(1,n+1):v=jadd(v,js(jm(DJ[k],CJ[n-k]),F(k,n)))
 CJ.append(v)
BJ=ja(1);pq=ja(1)
for n in range(1,NW+1):
 pq=js(jm(pq,qjet),119+n)
 BJ=jadd(BJ,jm(CJ[n],pq))
Mb=BJ[0]-1
assert Mb<F(3,4)
logB=jl(BJ,1-Mb)
# E=L-X, positive jet for explicit terms and -log B
coef=F(1);sh=[F(21,10)]
for n in range(1,Njet+1):
 coef*=abs(F(3,2)-(n-1))/n/tmin
 sh.append(F(21,10)*coef)
logt=[F(0)]+[F(1,n)/tmin**n for n in range(1,Njet+1)]
Er=jadd(jadd(js(sh,471),js(logt,60)),
         jadd(jl(js(U,F(3,2)),1-F(3,2)*U0),js(jl(Del,1-Del[0]),120)))
Er=jadd(Er,logB)
E2,E3,E4=[jd(Er,n) for n in range(2,5)]
Fmin=36*tmin-p1
Pmin=1120*Fmin
Fmax=36*tmax+p1
fp=F(37);fpp=F(6,5)
r0=pmax+fp/Fmin
combS=36*tmax+p1+2*pmax*fp/Fmin+2*(fp/Fmin)**2+fpp/Fmin
Gx=p1+fpp/Fmin+(fp/Fmin)**2
e=E2/Pmin
e1=(E3+r0*E2)/Pmin
e2=(E4+2*r0*E3+combS*E2)/Pmin
GOUT=Gx+e2/(1-e)+e1**2/(1-e)**2
print('OUTER', 'M_B',float(Mb),'E2/3/4',*(float(v) for v in [E2,E3,E4]),'G_out',float(GOUT),flush=True)
assert e<1 and GOUT<2000

tmin,tmax=F(107,80),F(8,5)
U0=F(1,1500)
pmax,p1,p2,p3=F(8),F(27,10),F(11,10),F(13,10)
assert pmax*pmax>36*tmax and p1*p1*tmin>9
assert p2*2*tmin*F(1139,1000)>3
assert p3*4*tmin*tmin*F(1139,1000)>9
U=[U0,U0*pmax,U0*(pmax*pmax+p1)/2,
   U0*(pmax**3+3*pmax*p1+p2)/6,
   U0*(pmax**4+6*pmax**2*p1+3*p1**2+4*pmax*p2+p3)/24]
th0=F(9,50);assert th0*4*tmin*F(1139,1000)>1
thjet=[th0];f=F(1)
for n in range(1,Njet+1):
 f*=(F(3,2)+n-1)/n/tmin
 thjet.append(th0*f)
kjet=jadd(ja(F(1,2)),js(thjet,F(1,6)))
Hjet=jinv(js(U,F(3,2)),1-F(3,2)*U0)
Del=js(jm(kjet,U),119)
qjet=jm(U,jinv(Del,1-Del[0]))
# Signed coefficient polynomials of log Q(w), converted to positive jets only now
polys=[{} for _ in range(NW+1)]
for n in range(1,NW+1):
 pol={(0,0):119*lr[n]+lw[n]/4,(0,n):F((-1)**(n+1),n)}
 for m in range(1,n+1):
  val=(119*lj[m]-F(1,3)*F((-1)**(m+1),m))*wpowers[m][n]
  pol[(m,0)]=pol.get((m,0),F(0))+val
 if n==1:
  pol[(0,0)]+=F(119,2)
  pol[(1,0)]+=F(119,6)
 polys[n]={k:v for k,v in pol.items() if v}
thpow=[ja(1)];Hpow=[ja(1)]
for n in range(1,NW+1):
 thpow.append(jm(thpow[-1],thjet))
 Hpow.append(jm(Hpow[-1],Hjet))
DJ=[ja() for _ in range(NW+1)]
for n in range(1,NW+1):
 d=ja()
 for (i,j),v in polys[n].items():d=jadd(d,js(jm(thpow[i],Hpow[j]),abs(v)))
 DJ[n]=d
CJ=[ja(1)]
for n in range(1,NW+1):
 v=ja()
 for k in range(1,n+1):v=jadd(v,js(jm(DJ[k],CJ[n-k]),F(k,n)))
 CJ.append(v)
BJ=ja(1);pq=ja(1)
for n in range(1,NW+1):
 pq=js(jm(pq,qjet),119+n)
 BJ=jadd(BJ,jm(CJ[n],pq))
Mb=BJ[0]-1
assert Mb<F(3,4)
logB=jl(BJ,1-Mb)
# E=L-X, positive jet for explicit terms and -log B
coef=F(1);sh=[F(21,10)]
for n in range(1,Njet+1):
 coef*=abs(F(3,2)-(n-1))/n/tmin
 sh.append(F(21,10)*coef)
logt=[F(0)]+[F(1,n)/tmin**n for n in range(1,Njet+1)]
Er=jadd(jadd(js(sh,471),js(logt,60)),
         jadd(jl(js(U,F(3,2)),1-F(3,2)*U0),js(jl(Del,1-Del[0]),120)))
Er=jadd(Er,logB)
E2,E3,E4=[jd(Er,n) for n in range(2,5)]
Fmin=36*tmin-p1
Pmin=1500*Fmin
Fmax=36*tmax+p1
fp=F(37);fpp=F(6,5)
r0=pmax+fp/Fmin
combS=36*tmax+p1+2*pmax*fp/Fmin+2*(fp/Fmin)**2+fpp/Fmin
Gx=p1+fpp/Fmin+(fp/Fmin)**2
e=E2/Pmin
e1=(E3+r0*E2)/Pmin
e2=(E4+2*r0*E3+combS*E2)/Pmin
GOUT=Gx+e2/(1-e)+e1**2/(1-e)**2
print('OUTER', 'M_B',float(Mb),'E2/3/4',*(float(v) for v in [E2,E3,E4]),'G_out',float(GOUT),flush=True)
assert Pmin-E2>60000 and (r0*Pmin+E3)/(Pmin-E2)<10
assert E2<Pmin
print("PASS_INNER_MODEL_CURVATURE_AND_RATIO")

# -------- Remainder of full Gamma model / theta on discs radius 1/8 --------
thMax,HMax=F(1,5),F(501,500)
dmaj=[F(0)]*(NW+1)
for n in range(1,NW+1):
 dmaj[n]=sum(abs(v)*thMax**i*HMax**j for (i,j),v in polys[n].items())
cmaj=[F(1)]
for n in range(1,NW+1):
 cmaj.append(sum(F(k,n)*dmaj[k]*cmaj[n-k] for k in range(1,n+1)))
def rising(n):
 v=1
 for k in range(n):v*=120+k
 return v
def main(D):return sum(cmaj[n]*rising(n)/F(D)**n for n in range(1,NW+1))
def ex_lo(x,n=90):return sum(x**k/F(factorial(k)) for k in range(n))
def ex_hi(x,n=90):return ex_lo(x,n)+(x**n/F(factorial(n)))/(1-x/F(n+1))
logQ=sum(dmaj[n]*F(3,10)**n for n in range(1,NW+1)) +F(170)*F(3,5)**(NW+1)/(1-F(3,5))
assert logQ<F(69,20) and ex_hi(F(69,20))<32
assert main(1185)<F(3,5)
local=F(32)*rising(26)/(F(3,10)*1185)**26/(1-F(250)/(F(3,10)*1185))
markov=F(1000,2718)**125
vv=1-F(11,200)-F(1,2)
h=HMax/F(1185)
tailQ=markov*(vv**(-120)+2*120*h*vv**(-121)+120*121*h*h*vv**(-122))
tailP=markov*2**120*(1+main(F(1185,2)))
assert 5000*F(1000,2718)**1875 < F(1,10**700)
thetaTail=F(1,10**700)
eps=local+tailQ+tailP+thetaTail
print('REMAINDER',*(float(v) for v in [local,tailQ,tailP]),'eps',float(eps),flush=True)
assert eps<F(1,10**8)
# log(1+(B-B25)/B25), analytic on outer disc, |log ratio|<3e-8
assert F(1,10**8)/F(2,5)<F(3,10**8) / (1+F(3,10**8))
# any T on desired tube |T-t|<=0.1 has complex disk radius 1/50 within 1/8
D2=2*F(3,10**8)*50**2
D3=6*F(3,10**8)*50**3
D4=24*F(3,10**8)*50**4
assert D2<F(1,1000) and D3<F(1,10) and D4<5
Gmodel=value+tailbound
assert Gmodel<4
m0=F(60000)-D2
ratio=(D3+10*D2)/m0
change=D4/m0 + (4+100)*D2/m0 + ratio*(20+ratio)
assert change<F(1,1000)
print('FULL', 'Gmodel',float(Gmodel),'Gdelta',float(change),'Gfull_ub',float(Gmodel+change),flush=True)
assert Gmodel+change<3
print('CERTIFIED_FULL_THETA_G_LT_3_ON_[23/16,3/2]_TUBE_RADIUS_1/10')
# Mixed kernel and 100x100 norm, conditional only on previously certified inverse xi on |z|<=16.
mu=ex_hi(F(3,400))-1
rr=F(5,8)
SS=sum(rr**k/F(k+1) for k in range(1,101))+rr**101/(F(102)*(1-rr))
Rbudget=100*mu*SS**2
Kerr=ex_hi(Rbudget)-1
assert Rbudget<F(1,4) and Kerr<F(3,10)
print('KERNEL','U_sup',float(mu),'Rnorm',float(Rbudget),'Kerr',float(Kerr),flush=True)
print('ALL_j_LE_100_SIGNATURE_ON_[23/16,3/2]')
