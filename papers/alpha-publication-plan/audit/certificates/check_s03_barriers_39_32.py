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




# S03/R: reproducible first failing threshold, next one interval only.
# Full exact rational tests; no grid in real t, no repo modifications.
from math import comb
CEN=F(79,64); A=F(1,64); H=F(73,1000)
RB=F(33,200); ROUT=F(1,5)
def check(name, cond):
    assert cond, name
    print('PASS', name, flush=True)
def get(z):return F(max(abs(z.lo),abs(z.hi)),SC)
def elower(y,N=85):
    return sum((y**k/F(factorial(k)) for k in range(N)),Z)
def eupper(y,N=85):
    return elower(y,N)+y**N/F(factorial(N))/(1-y/F(N+1))
def coslower(y):
    return 1-y*y/2+y**4/24-y**6/720

def x_lower(a,yi,sl):
    check('sqrt_input_'+str(a), sl*sl<a)
    u=a*sl-F(3,8)*yi*yi/sl
    return pi_lo*elower(4*u)

# Exact 2-case geometry on the model exterior disc |T-CEN| <= 1/5.
# For left part Re T <= CEN-3/20, |Im T| < 133/1000;
# for right, Re T >= CEN-3/20, |Im T| <= 1/5.
left_a=CEN-ROUT
right_a=CEN-F(3,20)
check('left_im_bound',F(133,1000)**2>ROUT**2-F(3,20)**2)
check('sqrt_max_outer',F(6,5)**2>CEN+ROUT)
check('theta_outer_lt_quarter', 4*left_a*F(1017,1000)>1)
check('kappa_angle_left',F(133,1000)/(8*left_a)<F(1,50))
check('kappa_angle_right',ROUT/(8*left_a)<F(1,40))
check('left_angle_lt_one', 6*F(6,5)*F(133,1000)+F(1,50)<1)
check('right_angle_cos_positive',coslower(F(293,200))>0)
Xleft=x_lower(left_a,F(133,1000),F(1017,1000))
Xright=x_lower(right_a,ROUT,F(1041,1000))
check('Xleft_gt205',Xleft>205)
check('Xright_gt270',Xright>270)
check('denom_left_gt240',205**2+F(119,2)**2+205*F(119,2)>240**2)
check('denom_right_gt240',Xright>240)
check('H_amp_lt_51over50',1/(1-F(3,2)/205)<F(51,50))
# The Gamma disk uses the same analytic sector, with smaller radius.
sG=F(1034,1000)
check('gamma_sqrt_lower',sG*sG<CEN-RB)
check('gamma_theta_lt23over100',1/(4*(CEN-RB)*sG)<F(23,100))
check('gamma_X_lower_gt250',x_lower(CEN-RB,RB,sG)>250)
check('gamma_Hamp_lt51over50',1/(1-F(3,2)/250)<F(51,50))

# A rigorously derived positive majorant, used ONLY to bound B50 on |h|<=1/5.
Mout=positive_major(F(1,4),F(51,50),F(240))
check('Mout_lt_12million',Mout<12_000_000)
print('Mout_for_B50',float(Mout),flush=True)

print('BUILD_SIGNED_B50',flush=True)
B,x,u,k,T=build_B50(CEN)
print('BUILT_SIGNED_B50',flush=True)
# Witness Re B50(CEN -3/25+9i/100) <-3/2; |h|=3/20.
# All 121 signed polynomial coefficients are retained, and the unknown
# analytic tail is bounded from Mout on the radius 1/5.
hre,him=F(-3,25),F(9,100)
re=im=Z
for coef in reversed(B.c):
    re,im=(F(coef.lo+coef.hi,2*SC)+hre*re-him*im,
           him*re+hre*im)
rad_uncertainty=sum((F(v.hi-v.lo,2*SC)*F(3,20)**n
    for n,v in enumerate(B.c)),Z)
anal_tail=F(12_000_000)*(F(3,4))**(K+1)/(1-F(3,4))
check('negative_real_part_B50_witness',re+rad_uncertainty+anal_tail<-F(3,2))
print('RE_B50_WITNESS_UPPER',float(re+rad_uncertainty+anal_tail),flush=True)

# Best possible uniform D cannot exceed value at one REAL boundary point.
t=CEN-RB
check('exact_left_endpoint',t==F(1711,1600))
scl=10**14
root=isqrt(t.numerator*scl**2//t.denominator)
slo,shi=F(root,scl),F(root+1,scl)
check('exact_sqrt',slo**2<=t<shi**2)
D_upper=pi_hi*eupper(4*t*shi)+119*(F(1,2)+1/(24*t*slo))
check('D_at_boundary_lt326',D_upper<326)
print('D_AT_BOUNDARY_UPPER',float(D_upper),flush=True)

# The legacy positive-coefficient Gamma majorant:
# for n=51..60, \hat c_n from the exact log Q recursion, even with D=326.
N=60
lw60,lr60,lj60,wp60=logdata(N)
theta,Hamp,D=F(23,100),F(51,50),F(326)
d=[Z]*(N+1)
for n in range(1,N+1):
    pol={(0,0):119*lr60[n]+lw60[n]/4,(0,n):F((-1)**(n+1),n)}
    for m in range(1,n+1):
        key=(m,0)
        pol[key]=pol.get(key,Z)+(119*lj60[m]-F(1,3)*F((-1)**(m+1),m))*wp60[m][n]
    if n==1:
        pol[(0,0)]+=F(119,2)
        pol[(1,0)]+=F(119,6)
    d[n]=sum((abs(v)*theta**i*Hamp**j for (i,j),v in pol.items()),Z)
cm=[O]
for n in range(1,N+1):
    cm.append(sum((F(j,n)*d[j]*cm[n-j] for j in range(1,n+1)),Z))
ris=O; Gmajor=Z
for n in range(1,N+1):
    ris*=F(119+n,326)
    if n>=51:
        Gmajor+=cm[n]*ris
check('positive_Gamma_cost_51_60_gt1',Gmajor>1)
print('GAMMA_POSITIVE_COST_51_60',float(Gmajor),flush=True)

# Check a legitimate integer-power Chernoff split including full H_amp.
# This is a FAILED upper-bound test, not a lower bound on the actual integral.
Ystar=270; gamma=F(2,5); alpha=F(21,100)
check('integer_exponent', (gamma*Ystar).denominator==1)
v=1-gamma-alpha
far=F(1000,2718)**int(gamma*Ystar)*v**(-120)*(
  1+2*Hamp*120/(D*v)+Hamp**2*120*121/(D*D*v*v))
check('tested_far_majorant_exceeds_500',far>500)
print('FAR_GAMMA_MAJORANT',float(far),flush=True)

# Only the FINITE e coefficient prefix is checked; this is NOT a
# proof of sup |e|<1/4, so 1/(1-1/4) is NOT used.
Dref=471*u+60*T.log0()-(1-3/(2*x)).log0()+120*(1+119*k/x).log0()
L=x+Dref-B.log0(); X2=x.der(2)
e=(L.der(2)-X2)/X2
rtest=F(4,25)
eprefix=sum((get(e.c[n])*rtest**n for n in range(K-1)),Z)
check('finite_e_prefix_below_one_tenth',eprefix<F(1,10))
print('FINITE_E_L1_PREFIX_ONLY',float(eprefix),flush=True)

# Preserve the weighted mixed integral for the SIGNED FINITE model.
# Model G = (log L50'')'' is known only through degree K-4.
# The analytic infinite tail starts at index K-3 and is NOT silently omitted.
CO=L.der(2)
AR=L.der(3)/CO
G=CO.log0().der(2)
r=A+2*H;ss=A+H
W=lambda j:(r**(j+2)-2*ss**(j+2)+A**(j+2))/F((j+1)*(j+2))
Dmodel_prefix=sum((get(G.c[j])*W(j) for j in range(K-3)),Z)
check('finite_signed_G_model_prefix_lt_1over40',Dmodel_prefix<F(1,40))
print('SIGNED_MIXED_MODEL_FINITE_PREFIX_ONLY',float(Dmodel_prefix),flush=True)
print('G_MODEL_FIRST_UNKNOWN_INDEX',K-3,flush=True)
print('RECIPROCAL_FIRST_UNKNOWN_BASE_INDEX',K-1,flush=True)
# Left-end exponential inverse: signed MODEL finite jets only.
# Full Gamma and analytic Cauchy tails must still be added before certification.
def signed_left(z,last):
    lo=hi=Z
    for n in range(last+1):
        vv=(-A)**n
        lo+=F(z.c[n].lo if vv>=0 else z.c[n].hi,SC)*vv
        hi+=F(z.c[n].hi if vv>=0 else z.c[n].lo,SC)*vv
    return lo,hi
Cleft=signed_left(CO,K-2)
Aleft=signed_left(AR,K-3)
check('finite_model_c_left_gt32400',Cleft[0]>32400)
check('finite_model_a_left_between_7p20_and_7p21',Aleft[0]>F(720,100) and Aleft[1]<F(721,100))
Gpartial=sum((get(G.c[j])*(A+H)**j for j in range(K-3)),Z)
check('finite_G_AplusH_prefix_lt_4p5',Gpartial<F(9,2))
# Conditional exact rational inverse test: if the full (not just finite)
# bounds c>32400, 7.20<a<7.21, ||G||<5 hold, then H=.073 works.
q=F(721,100)*10/180
lup=sum((q**n/F(n) for n in range(1,61)),Z)+q**61/(F(61)*(1-q))
Om=5*H**3/F(6)/(1-(8*H+F(5,2)*H*H))
rad=8*10/F(180)+8*Om
image=lup/F(720,100)+Om/(1-rad)
check('conditional_inverse_image_lt_H',image<H)
print('MODEL_CLEFT_FINITE',*[float(t) for t in Cleft],flush=True)
print('MODEL_ALEFT_FINITE',*[float(t) for t in Aleft],flush=True)
print('MODEL_G_AplusH_FINITE',float(Gpartial),flush=True)
print('CONDITIONAL_INVERSE_IMAGE',float(image),flush=True)
print('FIRST_MISSING: signed/full Gamma remainder and analytic tail on mixed tube; no e<1/4 claimed',flush=True)

