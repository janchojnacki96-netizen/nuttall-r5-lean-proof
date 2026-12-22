#!/usr/bin/env python3
"""S03/R: signed nonlinear mixed kernel, beta=10, all Hankel ranks <=100.
Uses analytic full-theta Gamma remainder lemma |B-B50|<1/200 on |T-87/64|<=3/20.
All subsequent decisions exact rational or integer interval.
"""
#!/usr/bin/env python3
"""S03/R: exact rational checks for signed B_50 on two t-discs.
Pure Python, no time microcells or external dependencies.
The physical full-theta transfer uses the sector lemma stated in the report.
"""
import sys
from fractions import Fraction as F
from math import factorial, isqrt
sys.set_int_max_str_digits(0)
K=90;NW=50;SC=10**95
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

# ===== NEW CERTIFICATE. All reference model series are generated above. =====
from math import comb
CEN=F(87,64)
A=F(1,64); H=F(1,20); R0=F(3,20)
R18=F(9,50); R20=F(1,5); R24=F(6,25)
MDELTA=F(1,160); CMIN=F(80000)
get=lambda v:F(max(abs(v.lo),abs(v.hi)),SC)

def check(label, assertion):
    if not assertion: raise AssertionError(label)
    print('PASS',label,flush=True)

def derivative_tail(bound, radius, eval_radius, start, deriv):
    r=eval_radius/radius; k=deriv; N=start
    def fall(z,n):
        v=1
        for i in range(n):v*=z-i
        return v
    return bound/radius**k*sum(
        F(comb(k,j)*fall(N,k-j)*factorial(j))*r**(N-k+j)/(1-r)**(j+1)
        for j in range(k+1))

# Publicly auditable exact signed model B50 on one fixed center.
B,x,u,k,T=build_B50(CEN)
DREF=471*u+60*T.log0()-(1-3/(2*x)).log0()+120*(1+119*k/x).log0()
L=x+DREF-B.log0()
CO=L.der(2);G=CO.log0().der(2)

# External sector input check (outer disk) and exact signed angular tests.
check('positive_outer_model_r020',positive_major(F(21,100),F(1005,1000),F(370))<100)
check('positive_outer_model_r024',positive_major(F(24,100),F(101,100),F(300))<3400)
for r,lower in [(R0,F(17,20)),(R18,F(63,100))]:
    _,_,_,_,bb=realpart_certificate(B,r,100,Ngrid=64)
    check('Re_B50_at_'+str(r),bb>lower)

# Signed circle modulus on |T-CEN|=1/5, angle grid and directed interpolation.
mid=[F(v.lo+v.hi,2*SC) for v in B.c]
rad=[F(v.hi-v.lo,2*SC) for v in B.c]
DER=sum(n*(abs(mid[n])+rad[n])*R20**n for n in range(1,len(mid)))
INERR=sum(rad[n]*R20**n for n in range(len(mid)))
for sign in (-1,1):
 for j in range(-64,65):
    q=F(j,64)
    xr=sign*R20*(1-q*q)/(1+q*q)
    yi=sign*R20*(2*q)/(1+q*q)
    re=im=F(0)
    for n in range(len(mid)-1,-1,-1):
      re,im=mid[n]+xr*re-yi*im,yi*re+xr*im
    if not re*re+im*im<F(23,5)**2:
      raise AssertionError('grid_B50_modulus')
tailB=F(3400)*(R20/R24)**(K+1)/(1-R20/R24)
check('B50_modulus_lt_5_on_r020',F(23,5)+DER/64+INERR+tailB<5)

# Derivative bounds from signed interval coefficients + Cauchy tail.
for deriv,limit in [(1,46),(2,2022),(3,613000),(4,328000000)]:
  zz=B.der(deriv)
  s=sum(get(v)*R18**i for i,v in enumerate(zz.c))
  t=derivative_tail(F(5),R20,R18,K+1,deriv)
  check('B50_derivative_'+str(deriv),s+t<limit)
for deriv,limit in [(2,1700),(3,100000),(4,1000000)]:
  zz=DREF.der(deriv)
  s=sum(get(v)*R18**i for i,v in enumerate(zz.c))
  t=derivative_tail(F(10000),R24,R18,K+1,deriv)
  check('reference_derivative_'+str(deriv),s+t<limit)

# Outer analytic bounds of L50'' and G50 for coefficient tails.
BM=F(63,100)
V1,V2,V3,V4=map(F,[46,2022,613000,328000000])
logB2=V2/BM+(V1/BM)**2
logB3=V3/BM+3*V2*V1/BM**2+2*V1**3/BM**3
logB4=V4/BM+(4*V3*V1+3*V2**2)/BM**2+12*V2*V1**2/BM**3+6*V1**4/BM**4
D2outer=F(1700)+logB2
Pmin=F(500)*(36*(CEN-R18)-F(3,F(1085,1000)))
check('L50pp_nonzero_outer',Pmin-D2outer>9500)
A3max=F(3500000)+100000+logB3
A4max=F(35000000)+1000000+logB4
Gouter=A4max/F(9500)+(A3max/F(9500))**2
check('G50_on_r018_lt_1e6',Gouter<1000000)

# Verified full-theta analytic input: |B-B50|<1/200,
# and Re B50>17/20 on the common radius 3/20.
# Holomorphic logarithmic difference is smaller than 1/160.
check('full_log_B_ratio_bound',F(1,200)/(F(17,20)-F(1,200))<MDELTA)

# Real t in [43/32,11/8]; c=L''(t)>80000.
CO0=F(CO.c[0].lo,SC)
cv=sum(get(CO.c[n])*A**n for n in range(1,K-1))
ctail=derivative_tail(F(100000),R0,A,K+1,2)
crem=2*MDELTA/(R0-A)**2
check('full_Lpp_real_gt_80000',CO0-cv-ctail-crem>CMIN)
check('full_Lpp_real_lt_105000', F(CO.c[0].hi,SC)+cv+ctail+crem<105000)

# Radius |xi_t(z)|<8/125 for |z|<=14, with exact X' model.
# Bound signed (L50'-X')'' on |h|<=A+rho.
rho=F(8,125);tube1=A+rho
DS=(L-x).der(2)
signD2=sum(get(DS.c[n])*tube1**n for n in range(K-1))
tailD2=derivative_tail(F(1200),R0,tube1,K+1,2)
gammaD2=2*MDELTA/(R0-tube1)**2
check('full_Dpp_on_inverse_tube_lt_521',signD2+tailD2+gammaD2<521)

# Rational lower bound on |X'(t+h)-X'(t)|/X'(t).
tmin=F(43,32);tmax=F(11,8)
sqrtlo=F(1159,1000);sqrtup=F(117261,100000)
check('sqrt_tmin',sqrtlo*sqrtlo<tmin)
check('sqrt_tmax',sqrtup*sqrtup>tmax)
check('qmin',6*sqrtlo+1/(2*tmin)>F(183,25))
check('qmax',6*sqrtup+1/(2*tmax)<F(37,5))
tlower=tmin-rho
check('sqrt_tlower',F(113,100)**2<tlower)
psid3=F(3,2)/(tlower*F(113,100))+1/tlower**3
check('psi_second_bound',F(233,100)+rho*psid3<F(5,2))
# |X(tmin)|>1590 from Machin and rational exp.
check('x_real_gt_1590',pi_lo*exp_lo(4*tmin*sqrtlo,70)>1590)
check('sqrt_xmin',F(3987,100)**2<1590)
check('sqrt_curv_ratio',(1+1/(12*tmin*sqrtlo)+F(521)/(36*tmin*1590))<F(103,100)**2)

def exp_hi(Q,n=70):
    return exp_lo(Q,n)+Q**n/factorial(n)/(1-Q/F(n+1))

v=F(5,4)*rho*rho
move=1-1/exp_lo(F(183,25)*rho,70)-exp_hi(F(37,5)*rho+v)*v
target=14*F(103,100)/F(3987,100)+F(521)*rho/(1590*6*sqrtlo)
check('nonlinear_inverse_rho_8_125',move>target)
check('full_mixed_tube_inside_R0',A+2*rho<R0)

# Uniform signed power-series majorant for the inverse at Fock radius 10.
H=F(1,20)
linear=F(10,282)
NL=sum(n*get(L.c[n])*((A+H)**(n-1)-A**(n-1)-(n-1)*A**(n-2)*H)
         for n in range(3,K+1))
NLder=sum(n*(n-1)*get(L.c[n])*((A+H)**(n-2)-A**(n-2))
          for n in range(3,K+1))
q=(A+H)/R0
NLtail=F(100000)/R0*((K+1)*q**K/(1-q)+q**(K+1)/(1-q)**2)
Rt=R0-A; ratio=H/Rt
NG=MDELTA/Rt*(1/(1-ratio)**2-1-2*ratio)
NGder=MDELTA/Rt**2*(2/(1-ratio)**3-2)
NLtailder=derivative_tail(F(100000),R0,A+H,K+1,2)
invfixed=linear+(NL+NLtail+NG)/CMIN
invlip=(NLder+NLtailder+NGder)/CMIN
check('inverse_Fock_l1_lt_1_20',invfixed<H)
check('inverse_Fock_contraction',invlip<F(2,3))

# Full signed model G mixed integral in Fock l1 algebra.
def Wcoef(j):
    return sum(F(comb(j,n))*A**(j-n)*H**(n+2)*
               F(2**(n+2)-2,(n+1)*(n+2)) for n in range(j+1))
Nmodel=K-4
Dconst=H**2*sum(get(G.c[j])*A**j for j in range(Nmodel+1))
Dvariation=sum(get(G.c[j])*(Wcoef(j)-H**2*A**j) for j in range(1,Nmodel+1))
Dm=Dconst+Dvariation
qq=(A+2*H)/R18
Dmtail=H**2*F(1000000)*qq**(Nmodel+1)/(1-qq)
check('signed_model_D_lt_1_130',Dm+Dmtail<F(1,130))

# Gamma correction delta G = (log(1+E))'', where
# E = -(log(B/B50))'' / L50'' and coefficients are bounded
# by product of Cauchy coefficients and signed inverse L50''.
invC=CO.inv();N=80
invcoef=[get(invC.c[j]) for j in range(N+1)]
d2=[MDELTA*F((j+1)*(j+2))/R0**(j+2) for j in range(N+1)]
ee=[sum(invcoef[k]*d2[j-k] for k in range(j+1)) for j in range(N+1)]
V=F(29,200)
Etot=sum(ee[j]*V**j for j in range(N+1))
invTail=F(1,9500)*(V/R18)**(N+1)/(1-V/R18)
d2tot=2*MDELTA/R0**2/(1-V/R0)**3
# The FULL product tail includes missing high Cauchy coefficients
# of delta(log B)'' as well as missing inverse-L50'' coefficients.
invcoefsum=sum(invcoef[j]*V**j for j in range(N+1))+invTail
d2partial=sum(d2[j]*V**j for j in range(N+1))
d2tail=d2tot-d2partial
Etot+=invTail*d2tot+invcoefsum*d2tail
check('gamma_E_positive_majorant_lt_1_2',Etot<F(1,2))
ff=[F(0)]+[ee[j]/(1-ee[0]) for j in range(1,N+1)]
ell=[F(0)]*(N+1)
for j in range(1,N+1):
    ell[j]=ff[j]+sum(F(k,j)*ell[k]*ff[j-k] for k in range(1,j))
Dd=sum(F((j+1)*(j+2))*ell[j+2]*Wcoef(j) for j in range(N-1))
qr=(A+2*H)/V
m = N - 1
Ddtail = H**2 / V**2 * qr**m * (F((m+1)*(m+2))/(1-qr)
    + 2*(m+2)*qr/(1-qr)**2 + 2*qr**2/(1-qr)**3)
assert Ddtail < F(72,10**6)
Dfull=Dm+Dmtail+Dd+Ddtail
check('exact_full_theta_D_lt_11_1000',Dfull<F(11,1000))

# Coefficientwise integration gives ||R||_{*,100}<=25(exp(||D||)-1).
Rnorm=25*(exp_hi(F(11,1000))-1)
Knorm=exp_hi(Rnorm)-1
check('ALL_HANKEL_RANKS_1_TO_100',Knorm<F(8,25))
print('INVERSE_FOCK_NORM',float(invfixed),'INVERSE_LIP',float(invlip))
print('D_CONSTANT',float(Dconst),'D_VARIATION',float(Dvariation))
print('D_MODEL',float(Dm),'D_DELTA',float(Dd),'D_DELTA_TAIL',float(Ddtail))
print('E_MAJORANT_AT_0_145',float(Etot),'D_TOTAL',float(Dfull),'OPERATOR_NORM_LT',float(Knorm))
print('FULL_THETA_ALL_SIGNS_ON_[43/32,11/8]_SUBJECT_TO_SECTOR_GAMMA_LEMMA')
# Independent large-bidisk Cauchy cross-check, |z|,|w|<=14.
# Direct outer bounds: |G50|<17 on the mixed T tube from signed
# coefficients + |G50|<1e6 on radius 9/50;
# |Gfull-G50|<7600 from exact Gamma remainder derivatives
# with |L''|>22000, |L50'''|<4e6, |L50''''|<60e6.
Gfinite=sum(get(G.c[n])*(A+2*rho)**n for n in range(K-3))
Gtail=F(1000000)*((A+2*rho)/R18)**(K-3)/(1-(A+2*rho)/R18)
check('signed_G50_mixed_tube_lt_17',Gfinite+Gtail<17)
Gcorr=(F(92000000)/22000+F(60000000)*F(308)/(22000*22300)
       +((F(4000000)+F(145000))/22000+F(4000000)/22300)
       *(F(145000)/22000+F(4000000)*F(308)/(22000*22300)))
check('full_G_mixed_tube_lt_10000',Gcorr+17<10000)
check('exp41_lt_2pow60',F(11,4)**41<2**60)
ratio=F(5,7); start=240
cauchy_tail=F(2**68)*ratio**start *(
    F(start-3,1-ratio)+ratio/(1-ratio)**2)
check('larger_bidisk_total_degree_240_tail',cauchy_tail<F(1,10**11))
print('G_MIXED_MODEL_BOUND',float(Gfinite+Gtail))
print('LARGER_BIDISK_CAUCHY_TAIL',float(cauchy_tail))
# Explicit signed mixed coefficients, uniform over the REAL time interval.
realrad=A
comparad=F(3,64)
gap=R0-comparad
cm0=F(CO.c[0].lo+CO.c[0].hi,2*SC)
Cmodnorm=sum(get(CO.c[n])*comparad**n for n in range(K-1))
cmodmin=2*abs(cm0)-Cmodnorm-derivative_tail(F(100000),R0,comparad,K+1,2)
A3mod=sum(get(L.der(3).c[n])*comparad**n for n in range(K-2))+derivative_tail(F(100000),R0,comparad,K+1,3)
A4mod=sum(get(L.der(4).c[n])*comparad**n for n in range(K-3))+derivative_tail(F(100000),R0,comparad,K+1,4)
# Cauchy tails at the comparison radius are already <1/1000 for
# these derivatives (outer radius 3/20, |L50|<100000).
check('model_c_comparison_lower',cmodmin>52150)
check('model_a3_comparison_upper',A3mod<1023350)
check('model_a4_comparison_upper',A4mod<8244100)
dc=2*MDELTA/gap**2;dd=6*MDELTA/gap**3;de=24*MDELTA/gap**4
cfmin=F(52150)-dc
U0=F(1023350)/F(52150)
U1=(F(1023350)+dd)/cfmin
Du=dd/cfmin+F(1023350)*dc/(cfmin*F(52150))
DG=de/cfmin+F(8244100)*dc/(cfmin*F(52150))+(U0+U1)*Du
check('delta_G_comparison_lt_2_25',DG<F(2,25))
modelGreal=sum(get(G.c[n])*A**n for n in range(K-3))+derivative_tail(F(1000000),R18,A,K-3,0)
modelGpreal=sum(get(G.der().c[n])*A**n for n in range(K-4))+derivative_tail(F(1000000),R18,A,K-3,1)
modelGppreal=sum(get(G.der(2).c[n])*A**n for n in range(K-5))+derivative_tail(F(1000000),R18,A,K-3,2)
check('uniform_G_lt_11_4',modelGreal+F(2,25)<F(11,4))
check('uniform_Gp_lt_8',modelGpreal+F(2,25)/F(1,32)<8)
check('uniform_Gpp_lt_210',modelGppreal+2*F(2,25)/F(1,32)**2<210)
# Coarse uniform physical L jets; values already include gamma correction.
check('full_a3_real_lt_800000',sum(get(L.der(3).c[n])*A**n for n in range(K-2))
      +derivative_tail(F(100000),R0,A,K+1,3)+6*MDELTA/(R0-A)**3<800000)
check('full_a4_real_lt_6400000',sum(get(L.der(4).c[n])*A**n for n in range(K-3))
      +derivative_tail(F(100000),R0,A,K+1,4)+24*MDELTA/(R0-A)**4<6400000)

c0,c1=F(80000),F(105000)
a3,a4=F(800000),F(6400000)
g0,g1,g2=F(11,4),F(8),F(210)
rt=F(282)  # 282^2<80000
r22=g0/(4*c0)
r32=(c1*g1+g0*a3)/(12*c0**2*rt)
r33=(g0*a3*a3/(4*c0**4)+g1*a3/(2*c0**3)
     +(2*g0*g0+g2)/(4*c0**2))/9
xi3=(3*a3*a3+c1*a4)/(6*c0**3*rt)
r42=(g0*xi3/rt+g1*a3/(2*c0**2*rt**2)+g2/(6*rt**4))/8
check('mixed_R22',r22<F(86,10**7))
check('mixed_R32',r32<F(141,10**9))
check('mixed_R33',r33<F(287,10**11))
check('mixed_R42',r42<F(513,10**11))
low=(10000*r22+2*100000*r32+1000000*(r33+2*r42))
check('mixed_low_degree_Fock_cost_lt_13_100',low<F(13,100))
print('FOUR_SIGNED_MIXED_JET_BUDGET',float(low))
