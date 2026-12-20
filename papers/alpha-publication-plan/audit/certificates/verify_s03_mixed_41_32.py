#!/usr/bin/env python3
"""S03/R — one uniform interval [41/32,21/16], r<=100, full theta.
Pure Python 3; integer intervals and exact rational inequalities.
Assumes the analytically justified fixed-eta Gamma representation and
sector bounds. No time mesh, Lean, Codex, CI, Work, or repo changes.
"""
import sys
from fractions import Fraction as F
from math import factorial, isqrt
sys.set_int_max_str_digits(0)
K=110;NW=50;SC=10**95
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


# S03/R: next single interval [41/32,21/16].
# Full Gamma theta tail maintained; no time subdivision.
from math import comb,prod
CEN=F(83,64); A=F(1,64); H=F(7,125)
R0=F(3,20); RG=F(29,200); R17=F(17,100);R20=F(1,5);R24=F(6,25)
V=F(71,500); MD=F(1,50000)

def req(name,condition):
    if not condition: raise AssertionError(name)
    print('PASS',name,flush=True)
def get(z):return F(max(abs(z.lo),abs(z.hi)),SC)
def l1_series(P,rad,upto=None):
    return sum(get(t)*rad**n for n,t in enumerate(P.c[:upto]))
def derivative_tail(bound, radius, eval_radius, start, deriv):
    q=eval_radius/radius;d=deriv;N=start
    def fall(z,n):
        p=1
        for i in range(n):p*=z-i
        return p
    return bound/radius**d*sum(
        F(comb(d,j)*fall(N,d-j)*factorial(j))*q**(N-d+j)/(1-q)**(j+1)
        for j in range(d+1))
def exhi(v,n=110):
    return exp_lo(v,n)+v**n/factorial(n)/(1-v/F(n+1))
def xreal_lower(T):
    r=isqrt(T.numerator*SC*SC//T.denominator)
    return pi_lo*exp_lo(4*T*F(r,SC),100)
def xreal_upper(T):
    r=isqrt(T.numerator*SC*SC//T.denominator)+1
    return pi_hi*exhi(4*T*F(r,SC),100)
def Wcoef(j):return ((A+2*H)**(j+2)-2*(A+H)**(j+2)+A**(j+2))/F((j+1)*(j+2))

# Fully rational two-case disk geometry; no t-cells.
cen=CEN
def xlo(a,sqrt_lower,b):
    assert sqrt_lower*sqrt_lower<a
    return pi_lo*exp_lo(4*(a*sqrt_lower-F(3,8)*b*b/sqrt_lower),100)
def coslo(t):return 1-t*t/2+t**4/24-t**6/720

def ck(name,val):
 if not val:raise AssertionError(name)
 print('PASS',name)
# Gamma radius 3/20, split at ReT=cen-1/10
r=F(3,20)
xl=xlo(cen-r,F(10709,10000),F(14,125))
ck('Gamma_left_x_gt419',xl>419)
ck('Gamma_left_b_constraint',F(14,125)**2>r*r-F(1,10)**2)
ck('Gamma_left_angle',6*F(121,100)*F(14,125)+F(1,100)<F(83,100))
ck('Gamma_left_cos',coslo(F(83,100))>F(2,3))
ck('Gamma_left_D_gt460',419**2+F(119,2)**2+2*419*F(119,2)*F(2,3)>460**2)
xr=xlo(cen-F(1,10),F(1094,1000),r)
ck('Gamma_right_x_gt550',xr>550)
ck('Gamma_right_D_gt460',550-119*F(27,50)>460)

ck('full_theta_ReX_left_gt_250',419*F(2,3)>250)
ck('full_theta_ReX_right_gt_250',550*coslo(6*F(121,100)*F(3,20))>250)
ck('Gamma_sector',6*F(121,100)*F(3,20)+F(3,2)*F(3,20)/(cen-F(3,20))<F(3,2))

# model radius 1/5, split at ReT=cen-3/20
r=F(1,5)
xl=xlo(cen-r,F(1047,1000),F(133,1000))
ck('model20_left_x_gt302',xl>302)
ck('model20_left_b_constraint',F(133,1000)**2>r*r-F(3,20)**2)
ck('model20_left_angle',6*F(123,100)*F(133,1000)+F(1,50)<F(101,100))
ck('model20_left_cos',coslo(F(101,100))>F(1,2))
ck('model20_left_D_gt300',302**2+F(119,2)**2+2*302*F(119,2)*F(1,2)>300**2)
xr=xlo(cen-F(3,20),F(10709,10000),r)
ck('model20_right_x_gt400',xr>400)
ck('model20_right_D_gt300',400-119*F(3,5)>300)
# optional model radius 6/25, split at ReT=cen-9/50
r=F(6,25)
xl=xlo(cen-r,F(1027,1000),F(159,1000))
ck('model24_left_x_gt232',xl>232)
ck('model24_left_b_constraint',F(159,1000)**2>r*r-F(9,50)**2)
ck('model24_left_angle',6*F(124,100)*F(159,1000)+F(3,100)<F(61,50))
ck('model24_left_cos',coslo(F(61,50))>F(1,3))
ck('model24_left_D_gt250',232**2+F(119,2)**2+2*232*F(119,2)*F(1,3)>250**2)
xr=xlo(cen-F(9,50),F(1056,1000),r)
ck('model24_right_x_gt323',xr>323)
ck('model24_right_D_gt250',323-119*F(3,5)>250)
# model mixed-kernel and outer discs
ck('mixed_RG_x_gt427',xlo(cen-F(29,200),F(1073,1000),F(29,200))>427)
ck('model17_x_gt350',xlo(cen-F(17,100),F(1061,1000),F(17,100))>350)
# Geometry: the two-case estimates in the accompanying analysis give
# |x+119*kappa|>460 on R0 and >250 on R24, >300 on R20.
req('x_real_left_R0_gt_427',xreal_lower(CEN-R0)>427)
req('x_real_left_RG_gt_440',xreal_lower(CEN-RG)>440)
req('x_real_left_R17_gt_375',xreal_lower(CEN-R17)>375)
req('x_real_left_R20_gt_310',xreal_lower(CEN-R20)>310)
req('x_real_left_R24_gt_240',xreal_lower(CEN-R24)>240)
req('x_real_right_RG_lt_4000',xreal_upper(CEN+RG)<4000)
req('theta_R0',F(1,4*(CEN-R0)*F(107,100))<F(11,50))
req('theta_R24',F(1,4*(CEN-R24)*F(102,100))<F(1,4))
req('amp_H_R24',F(1,1-F(3,2*240))<F(51,50))
req('M_B_R20',positive_major(F(1,4),F(51,50),F(300))<4000)
req('M_B_R24',positive_major(F(1,4),F(51,50),F(250))<2000000)

# Positive majorant of log Q on r=.62, with exact 60-term coefficients.
NLOG=60;lw60,lr60,lj60,wp60=logdata(NLOG)
Th=F(11,50);Ha=F(51,50);rW=F(31,50)
ds=[Z]*(NLOG+1)
for n in range(1,NLOG+1):
    p={(0,0):119*lr60[n]+lw60[n]/4,(0,n):F((-1)**(n+1),n)}
    for m in range(1,n+1):
        key=(m,0)
        p[key]=p.get(key,Z)+(
            119*lj60[m]-F(1,3)*F((-1)**(m+1),m))*wp60[m][n]
    if n==1:p[(0,0)]+=F(119,2);p[(1,0)]+=F(119,6)
    ds[n]=sum(abs(v)*Th**a*Ha**b for (a,b),v in p.items())
logQ=(sum(ds[n]*rW**n for n in range(1,NLOG+1))
      +F(350)*(rW/F(3,4))**(NLOG+1)/(1-rW/F(3,4)))
# On |w|=3/4: |log(1+w)|<=log4<7/5,
# |log(log(1+w)/w)|<21/10, |log J|<1/3,
# |log(1+theta log(1+w))|/3<1/5,
# |log(1+H_amp w)|<8/5, kappa<27/50.
outer_log=(119*F(21,10)+119*F(1,3)+F(1,5)+F(7,20)
    +F(8,5)+119*F(27,50)*F(3,4))
req('outer_logQ_under_350',outer_log<350)
req('log4_lt_7_5',exp_lo(F(7,5),100)>4)
req('log_R_bound',exp_lo(F(21,10),100)>F(15,2))
req('log_J_bound',exp_lo(F(1,3),100)>F(4,3))
req('log_1plus_Hw_bound',exp_lo(F(8,5),100)>F(200,47))
req('J_minus1_lt_quarter', (F(77,250)/(2*(1-F(77,250))))<F(1,4))
req('logQ_at_31_50_lt_20',logQ<20)
req('exp20_lt_5e8',exhi(F(20))<500000000)

# Full amplitude factor (1+H_amp*Y/D)^2: H_amp=51/50>1.
D=F(460);Y=270;gam=F(2,5);alpha=F(7,50)
v=1-gam-alpha
local=F(500000000)*prod(range(120,171))/(rW*D)**51/(1-F(Y)/(rW*D))
assert (gam*Y).denominator==1
far=F(1000,2718)**int(gam*Y)*v**(-120)*(
    1+2*Ha*120/(D*v)+Ha**2*120*121/(D*D*v*v))
poly=F(1000,2718)**int(gam*Y)*(1-gam)**(-120)*positive_major(Th,Ha,D*(1-gam))
theta_tail=F(1,10**200)
epsilon=local+far+poly+theta_tail
req('Gamma_local_lt_1e5',local<F(1,100000))
req('Gamma_far_lt_1e6',far<F(1,1000000))
req('Gamma_poly_lt_1e12',poly<F(1,10**12))
req('Gamma_total_lt_1e5',epsilon<F(1,100000))
print('GAMMA',*[float(t) for t in (local,far,poly,epsilon)],flush=True)

# Signed model, Re positive on two discs.
B,x,u,k,T=build_B50(CEN)
DREF=471*u+60*T.log0()-(1-3/(2*x)).log0()+120*(1+119*k/x).log0()
L=x+DREF-B.log0()
CO=L.der(2);G=CO.log0().der(2);AR=L.der(3)/CO;invC=CO.inv()
Bstat=realpart_certificate(B,R0,4000,Ngrid=256)
req('Re_B50_R0_gt_7_10',Bstat[-1]>F(7,10))
Bstat17=realpart_certificate(B,R17,4000,Ngrid=256)
req('Re_B50_R17_gt_3_10',Bstat17[-1]>F(3,10))
req('log_full_to_model',epsilon/(F(7,10)-epsilon)<MD)
print('ReB',float(Bstat[-1]),float(Bstat17[-1]),flush=True)

# Exterior model L50-X: |DREF|<1100, |log B50|<20, hence <1300 on R17.
req('outer_log_B_upper',exp_lo(F(9),100)>4000 and exp_lo(F(2),100)>F(10,3))
req('DREF_outer_lt_1100',
    471*2+60+1+120*(119*F(3,5)/350)/(1-119*F(3,5)/350)<1100)
req('L50_minus_x_outer_lt_1300',1100+13<1300)
M_D=F(1300)
# Signed deltas, with full infinite Taylor tails from R17.
E={}
for j in (2,3,4):
    E[j]=l1_series(L.der(j)-x.der(j),RG,K-j+1)+derivative_tail(M_D,R17,RG,K+1,j)
req('signed_delta2',E[2]<1000)
req('signed_delta3',E[3]<120000)
req('signed_delta4',E[4]<90000000)
# Model X derivatives.  q=6sqrt(T), q'=3/sqrt(T), q''=-3/(2T^1.5), q'''=9/(4T^2.5).
qmax=F(37,5);qp=F(3);qpp=F(2);qppp=F(3)
x3max=F(4000)*(qmax**3+3*qmax*qp+qpp)
x4max=F(4000)*(qmax**4+6*qmax**2*qp+3*qp**2+4*qmax*qpp+qppp)
Pmin=F(427)*(36*(CEN-RG)-F(3,107)/F(1,100))
req('Pmin_R_G_gt_16000',Pmin>16000)
req('L50pp_nonzero_RG',Pmin-E[2]>15000)
Gout=(x4max+E[4])/(Pmin-E[2])+((x3max+E[3])/(Pmin-E[2]))**2
req('G50_R_G_lt_30000',Gout<30000)
print('MODEL_EXTERIOR',*[float(v) for v in (E[2],E[3],E[4],Pmin,Gout)],flush=True)

rG=A+H
Gmodel=l1_series(G,rG,K-3)+F(30000)*(rG/RG)**(K-3)/(1-rG/RG)
Amid=F(AR.c[0].lo+AR.c[0].hi,2*SC)
Adev=l1_series(AR-PS(Amid),A,K-2)+F(1000)*(A/RG)**(K-2)/(1-A/RG)
req('model_a_lower',Amid-Adev>F(37,5)+F(1,1000))
req('model_a_upper',Amid+Adev<F(151,20)-F(1,1000))
req('model_G_lt_4',Gmodel<4)
print('MODEL',*[float(v) for v in (Gmodel,Amid,Adev)],flush=True)

# Full gamma correction G-G50 via E=-(log B/B50)''/L50''.
qmodel=[l1_series(invC.der(j),rG,K-j-1)+derivative_tail(F(1,15000),RG,rG,K-1,j)
        for j in (0,1,2)]
Dn={j:MD*factorial(j)/R0**j/(1-rG/R0)**(j+1) for j in (2,3,4)}
e0=Dn[2]*qmodel[0]
e1=Dn[3]*qmodel[0]+Dn[2]*qmodel[1]
e2=Dn[4]*qmodel[0]+2*Dn[3]*qmodel[1]+Dn[2]*qmodel[2]
Gcor=e2/(1-e0)+e1**2/(1-e0)**2
req('Gamma_E_small',e0<F(1,100))
req('full_G_lt_5',Gmodel+Gcor<5)

# Signed model lower L'', and a=L'''/L'' across t in [41/32,21/16].
co0=F(CO.c[0].lo,SC)
co_var=l1_series(CO-PS(CO.c[0]),A,K-2)
Cmin=co0-co_var-derivative_tail(F(10000),R0,A,K+1,2)-2*MD/(R0-A)**2
req('full_c_gt_50000',Cmin>50000)
Aratioerr=(F(151,20)*2*MD/(R0-A)**2+6*MD/(R0-A)**3)/Cmin
req('full_a_interval',Amid-Adev-Aratioerr>F(37,5) and Amid+Adev+Aratioerr<F(151,20))

# Exponentially preconditioned inverse L' in the beta=10 l1 algebra.
a0=F(37,5);a1=F(151,20);Gmax=F(5);root=F(224)
req('sqrt_c_lower',root*root<Cmin)
def qceil(x, digits=40):
    s=10**digits
    return F((x.numerator*s+x.denominator-1)//x.denominator,s)
Exp=qceil(exhi(a1*H+Gmax*H*H/2))
Omega=Gmax*H**3/F(6)*Exp
Omegap=Gmax*H*H/F(2)*Exp
rad=qceil(a1*F(10)/root+a1*Omega)
req('inverse_log_radius_lt_1',rad<1)
logupper=qceil(sum(rad**n/F(n) for n in range(1,26))+rad**26/(F(26)*(1-rad)))
invfixed=logupper/a0;invlip=Omegap/(1-rad)
req('inverse_ball',invfixed<H)
req('inverse_contract',invlip<F(1,10))
req('joint_tube',A+2*H<R0)
print('INVERSE',float(invfixed),float(invlip),flush=True)

# Mixed integrated signed G, infinity Cauchy tail at R_G.
Dm=sum(get(G.c[j])*Wcoef(j) for j in range(K-3))
qG=(A+2*H)/RG
Dmtail=H**2*F(30000)*qG**(K-3)/(1-qG)
req('model_mixed_D_lt_1_70',Dm+Dmtail<F(1,70))


# Direct ALL-ORDER bound for full Gamma difference in the mixed form.
# E=-(log(B/B50))''/L50'', G-G50=(log(1+E))''.
# All norms are coefficient l1 on h at r=A+2H, not truncated jets.
def qup(x):
    s=10**40
    return F((x.numerator*s+x.denominator-1)//x.denominator,s)
r=A+2*H
Qn=[qup(l1_series(invC.der(j),r,K-j-1)
    +derivative_tail(F(1,15000),RG,r,K-1,j)) for j in (0,1,2)]
Dn={j:qup(MD*factorial(j)/R0**j/(1-r/R0)**(j+1)) for j in (2,3,4)}
E2=Dn[2]*Qn[0]
E3=Dn[3]*Qn[0]+Dn[2]*Qn[1]
E4=Dn[4]*Qn[0]+2*Dn[3]*Qn[1]+Dn[2]*Qn[2]
Gcor=E4/(1-E2)+E3**2/(1-E2)**2
req('Gamma_error_E_small',E2<F(1,100))
req('Gamma_mixed_correction_lt_1_500',H**2*Gcor<F(1,500))
Dfull=qup(Dm)+qup(Dmtail)+H**2*qup(Gcor)
req('full_mixed_D_lt_1_60',Dfull<F(1,60))
# e^u-1 <= u/(1-u) for u<1; applied twice.
# If D<1/60, then |R|<25/59, |K-J|<25/34<3/4.
Kbound=F(25,34)
req('all_100_signs_norm_lt_3_4',Kbound<F(3,4))
print('MIXED',*[float(z) for z in (Dm,Dmtail,H**2*Gcor,Dfull,Kbound)],flush=True)
print('CERTIFIED [41/32,21/16] UNDER THE STATED ANALYTIC GEOMETRY/SECTOR LEMMAS',flush=True)
