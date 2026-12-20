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
K=120;NW=50;SC=10**95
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





# Independent one-card model modulus and exact-Gamma Y-tail tests.
from math import comb
CEN=F(159,128); RB=F(3,20); OUT=F(1,5)
def check(name, cond):
 assert cond, name
 print('PASS', name, flush=True)
def exp_hi(v,n=85):
 assert v>=0 and v<n+1
 return exp_lo(v,n)+v**n/F(factorial(n))/(1-v/F(n+1))
def cos_lo(v):
 return 1-v*v/2+v**4/24-v**6/720
def xl(a,s,y):
 check('sqrt_'+str(a),s*s<a)
 return pi_lo*exp_lo(4*(a*s-F(3,8)*y*y/s))

# Exterior model |B50| bound for Cauchy, valid for entire radius 1/5.
a_left=CEN-OUT
ar=CEN-F(3,20)
check('outer_im',F(133,1000)**2>OUT*OUT-F(3,20)**2)
check('outer_sqrt_max',F(121,100)**2>CEN+OUT)
check('theta_outer_lt_quarter',4*a_left*F(1017,1000)>1)
Xlo1=xl(a_left,F(1017,1000),F(133,1000))
Xlo2=xl(ar,F(1041,1000),OUT)
check('outer_X_left_gt205',Xlo1>205)
check('outer_X_right_gt270',Xlo2>270)
ang=6*F(121,100)*F(133,1000)+F(1,50)
check('outer_D_gt240',Xlo1**2+F(119,2)**2+119*Xlo1*cos_lo(ang)>240**2)
check('outer_Hamp',1/(1-F(3,2)/205)<F(51,50))
Mout=positive_major(F(1,4),F(51,50),F(240))
check('Mout_lt_12million',Mout<12_000_000)

print('BUILD_SIGNED_B50',flush=True)
B,_,_,_,_=build_B50(CEN)

def floor(v):return v.numerator//v.denominator
def ceil(v):return -floor(-v)
# Fixed-point directed interval arithmetic (scale 10^35).
S2=10**35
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
coefs=[I2(z.lo//(SC//S2),ceil(F(z.hi,SC//S2))) for z in B.c]
D=Z;D2=Z;v=O
for n,b in enumerate(B.c):
 if n:v*=RB
 if n:
  D+=n*F(max(abs(b.lo),abs(b.hi)),SC)*v
  D2+=n*n*F(max(abs(b.lo),abs(b.hi)),SC)*v
Ngrid=512
check('angular_Lipschitz_lt_3over20',D/Ngrid<F(3,20))
check('angular_second_derivative_lt_10000',D2<10000)
q=RB/OUT
tail=Mout*q**(K+1)/(1-q)
check('model_full_Taylor_tail_lt_1e_minus7',tail<F(1,10**7))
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
check('node_min_abs_gt_24over25',min_sq>(F(24,25)*S2)**2)
winding=0; crossings=0
for i,p1 in enumerate(points):
 p2=points[(i+1)%len(points)]
 y1,y2=p1[1],p2[1]
 if y1.pos() and y2.neg():direction=-1
 elif y1.neg() and y2.pos():direction=1
 elif y1.pos()==y2.pos() and y1.neg()==y2.neg():continue
 else:raise AssertionError('ambiguous imag signs at '+str(i))
 lam=(-y1)/(y2-y1)
 xcross=p1[0]+lam*(p2[0]-p1[0])
 if xcross.pos():winding+=direction;crossings+=1
 elif not xcross.neg():raise AssertionError('ambiguous ray crossing at '+str(i))
check('winding_zero',winding==0 and crossings==2)
check('polygon_modulus_gt_47over50',F(24,25)**2-F(3,20)**2>F(47,50)**2)
# Interpolate P(theta) linearly between rational sample nodes.
# Chord min >= 47/50; interpolation Peano remainder <= D2/(2*Ngrid**2).
# Infinite analytic tail is handled separately by 'tail'.
min_bound=F(47,50)-D2/(2*Ngrid**2)-tail
check('model_modulus_gt_23over25',min_bound>F(23,25))
print('MODEL_MIN_NODE',float(F(min_sq,S2*S2))**.5, 'MODEL_BOUNDARY_MIN',float(min_bound),flush=True)

# New one-card geometry and exact Gamma tail, retaining |F|^119.
check('gamma_disks',CEN-RB>1 and CEN+RB<2)
a1=CEN-RB;a2=CEN-F(7,50);a3=CEN-F(2,25)
y1=F(27,500);y2=F(127,1000);y3=RB
check('gamma_im_case1',y1*y1>RB*RB-F(7,50)**2)
check('gamma_im_case2',y2*y2>RB*RB-F(2,25)**2)
X1=xl(a1,F(1045,1000),y1)
X2=xl(a2,F(1049,1000),y2)
X3=xl(a3,F(1078,1000),y3)
D1sq=X1*X1+F(119,2)**2+119*X1*cos_lo(6*F(6,5)*y1+F(1,50))
D2sq=X2*X2+F(119,2)**2+119*X2*cos_lo(6*F(6,5)*y2+F(1,50))
check('gamma_D_gt350',D1sq>350**2 and D2sq>350**2 and X3-119*F(54,100)>350)
check('gamma_theta_lt23over100',1/(4*a1*F(1045,1000))<F(23,100))
check('gamma_kappa_lt54over100',F(1,2)+1/(24*a1*F(1045,1000))<F(54,100))
check('Re_q_ge_1over7000',F(2,5)*2400/(2400+65)**2>F(1,7000))
check('Xupper', (CEN+RB)**3<F(33,20)**2 and F(22,7)*exp_hi(F(33,5))<2400)
check('angle',6*F(6,5)*RB<F(11,10) and F(3,2)*RB/a1<F(21,100))
check('cos_argX',cos_lo(F(11,10))>F(2,5))
check('exp_log76over35', exp_lo(F(4,5))>F(76,35))
check('exp_log7over4',exp_lo(F(3,5))>F(7,4))
check('exp_log4',exp_lo(F(3,2))>4)
check('Q_Y_analytic_bound_exp150',F(3,2)+119*F(3,5)+119*F(54,100)*F(41,35)<150)
check('e_upper_11over4',exp_hi(O)<F(11,4))
local_err=F(10,9)*F(11,4)**150/10**120
check('Y_16_cells_Cauchy_remainder_lt_1e_minus53',local_err<F(1,10**53))
Y=320;Dgamma=350;gamma=F(2,5);alpha=F(19,100);Hamp=F(51,50)
check('integer_exponent',gamma*Y==128)
check('alpha_valid',119*F(54,100)/Dgamma<alpha)
eta=F(Y,7000)
beta=(1-eta/2+eta*eta/3)**119
check('F_amp_beta_lt_1over14',beta<F(1,14))
v=1-gamma-alpha
far=beta*F(1000,2718)**128*v**(-120)*(1+2*Hamp*120/(Dgamma*v)+Hamp**2*120*121/(Dgamma**2*v**2))
check('exact_Gamma_far_lt_1e_minus9',far<F(1,10**9))
Mknown=positive_major(F(23,100),Hamp,F(210))
polytail=F(1000,2718)**128*(1-gamma)**(-120)*Mknown
check('known_B50_polynomial_far_lt_1e_minus18',polytail<F(1,10**18))
print('GAMMA_FAR',float(far),'POLYNOMIAL_FAR',float(polytail),'LOCAL_REMAINDER',float(local_err),flush=True)
print('FIRST_MISSING: uniform signed finite sum of 16 Taylor-integrated Gamma cells on complex disk',flush=True)

# Incomplete centered Gamma moments, exactly (apart from rational exp enclosures):
def moment_cell(k,j,expm):
 """Returns a symbolic linear combination of e^(-20k),e^(-20(k+1)).
 expm(a) must provide a rigorous rational interval for exp(-a)."""
 from math import comb
 lo=20*k;hi=20*(k+1);mid=lo+10
 total=0
 for ell in range(j+1):
  rising=1
  for n in range(120,120+ell):rising*=n
  Slo=sum(F(lo**v,factorial(v)) for v in range(120+ell))
  Shi=sum(F(hi**v,factorial(v)) for v in range(120+ell))
  total+=comb(j,ell)*(-mid)**(j-ell)*rising*(expm(lo)*Slo-expm(hi)*Shi)
 return total
