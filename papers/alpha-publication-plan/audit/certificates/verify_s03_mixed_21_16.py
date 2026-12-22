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


# S03/R: candidate uniform signed mixed kernel on [21/16,43/32].
# Pure rational/integer interval arithmetic. No t-grid, no repo modifications.
from math import comb, prod
CEN=F(85,64); A=F(1,64); H=F(11,200)
R0=F(3,20); R16=F(4,25); R20=F(1,5); R24=F(6,25)
V=F(29,200)
MD=F(1,1000)


def require(name,ok):
    if not ok: raise AssertionError(name)
    print('PASS',name,flush=True)

def get(v): return F(max(abs(v.lo),abs(v.hi)),SC)
def exp_hi(Q,n=70):
    return exp_lo(Q,n)+Q**n/factorial(n)/(1-Q/F(n+1))
def xreal_lower(T):
    k=isqrt(T.numerator*SC*SC//T.denominator)
    return pi_lo*exp_lo(4*T*F(k,SC),70)
def xreal_upper(T):
    k=isqrt(T.numerator*SC*SC//T.denominator)+1
    return pi_hi*exp_hi(4*T*F(k,SC),70)
def derivative_tail(bound, radius, eval_radius, start, deriv):
    q=eval_radius/radius;d=deriv;N=start
    def fall(z,n):
        p=1
        for i in range(n):p*=z-i
        return p
    return bound/radius**d*sum(
        F(comb(d,j)*fall(N,d-j)*factorial(j))*q**(N-d+j)/(1-q)**(j+1)
        for j in range(d+1))
def l1_series(P,rad,upto=None):
    return sum(get(t)*rad**n for n,t in enumerate(P.c[:upto]))

def Wcoef(j):
    return ((A+2*H)**(j+2)-2*(A+H)**(j+2)+A**(j+2))/F((j+1)*(j+2))

# First verify angular geometry of x and q on R0 and model outer disks.
require('x_min_real_R0',xreal_lower(CEN-R0)>520)
require('x_min_real_R20',xreal_lower(CEN-R20)>379)
require('x_min_real_R24',xreal_lower(CEN-R24)>294)
require('x_max_real_R16',xreal_upper(CEN+R16)<5000)
# |x| has its minimum on each disc at its left real endpoint.
require('model_outer_D_gt_300',xreal_lower(CEN-R20)-119*F(11,20)>300)
# For R0 split Re T <= c-3/25 (left, |Im T|<=9/100), and right.
left=F(520); mag=119*F(23,50);cos=F(7,10)
require('gamma_left_denominator_gt_550',left**2+mag**2+2*left*mag*cos>550**2)
a=CEN-F(3,25);s=F(1099,1000);r=R0
require('gamma_right_complex_sqrt',s*s<a)
right_x=pi_lo*exp_lo(4*(a*s-F(3,8)*r*r/s),70)
require('gamma_right_denominator_gt_550',right_x-119*F(27,50)>550)
# <= 3/4 radians for relative x,kappa angle in left sector.
require('gamma_left_angle',6*F(61,50)*F(9,100)+F(1,12)<F(3,4))
require('gamma_kappa_modulus',F(1,24*(CEN-R0)*F(1085,1000))<F(7,200))
require('model_theta_R20',F(1,4*(CEN-R20)*F(106,100))<F(24,100))
require('model_amplitude_H',1/(1-F(3,2*xreal_lower(CEN-R20)))<F(101,100))

# Compute all signed interval coefficients and the model G, a=L'''/L''.
B,x,u,k,T=build_B50(CEN)
DREF=471*u+60*T.log0()-(1-3/(2*x)).log0()+120*(1+119*k/x).log0()
L=x+DREF-B.log0()
CO=L.der(2);G=CO.log0().der(2)
AR=L.der(3)/CO
invC=CO.inv()

# External model majorants (one disc per purpose, not time cells).
require('B50_outer_majorant_R20',positive_major(F(24,100),F(101,100),300)<3400)
for r,target in [(R0,F(4,5)),(R16,F(7,10))]:
    stat=realpart_certificate(B,r,3400,Ngrid=64)
    require('Re_B50_'+str(r),stat[-1]>target)
    print('Re_B50 lower',float(r),float(stat[-1]),flush=True)

# Gamma resummation: r_w=11/25, Y*=240, gamma=3/8, alpha=3/25.
# Direct positive coefficient recursion for log Q using all 60 terms.
NLOG=60
lw60,lr60,lj60,wp60=logdata(NLOG)
Th=F(21,100);Ha=F(101,100)
d=[Z]*(NLOG+1)
for n in range(1,NLOG+1):
    p={(0,0):119*lr60[n]+lw60[n]/4,(0,n):F((-1)**(n+1),n)}
    for m in range(1,n+1):
        pair=(m,0)
        p[pair]=p.get(pair,Z)+(
            119*lj60[m]-F(1,3)*F((-1)**(m+1),m)
        )*wp60[m][n]
    if n==1:
        p[(0,0)]+=F(119,2);p[(1,0)]+=F(119,6)
    d[n]=sum(abs(v)*Th**a*Ha**b for (a,b),v in p.items())
rw=F(11,25)
logQ=sum(d[n]*rw**n for n in range(1,NLOG+1)) +F(170)*(2*rw)**(NLOG+1)/(1-2*rw)
require('log_Q_r044_lt_9',logQ<9)
require('Q_sup_lt_8200',exp_hi(F(9))<8200)
D=F(550);Y=240;gam=F(3,8);alpha=F(3,25);v=1-gam-alpha
require('Gamma_exponential_slope',119*F(27,50)/D<alpha)
local=F(8200)*prod(range(120,171))/(rw*D)**51/(1-F(Y)/(rw*D))
e0=F(2718,1000)
far=e0**(-gam*Y)*v**(-120)*(
    1+Ha*F(240)/(D*v)+Ha**2*F(120*121)/(D**2*v**2))
poly=e0**(-gam*Y)*(1-gam)**(-120)*positive_major(Th,Ha,D*(1-gam))
# Exact infinite theta tail is bounded by the sector lemma at Re x>200.
# A crude 10^-200 is used: 2 n^-236 e^{-(n^2-1)Re x} summed n>=2.
require('Re_x_gt_200_on_R0', F(61,50)**2>CEN+R0 and 6*F(61,50)*R0<F(11,10) and 520*(1-F(11,10)**2/2)>200)
require('exact_theta_tail_lt_1e_200',6*F(11,4)**16*F(1000,2718)**600<F(1,10**200))
theta_tail=F(1,10**200)
epsilon=local+far+poly+theta_tail
require('full_gamma_remainder_lt_1_1400',epsilon<F(1,1400))
require('log_full_to_model_lt_1_1000', F(1,1400)/(F(4,5)-F(1,1400))<MD)
print('Gamma pieces',*[float(t) for t in (local,far,poly,epsilon)],flush=True)

# Outer analytic bounds of L50'' and G50 on R16, using signed B50 derivatives.
Vb=[F(0)]+[l1_series(B.der(j),R16)+
                derivative_tail(F(3400),R20,R16,K+1,j) for j in range(1,5)]
Vd={j:l1_series(DREF.der(j),R16)+
                derivative_tail(F(10000),R24,R16,K+1,j) for j in (2,3,4)}
bm=F(7,10)
LB2=Vb[2]/bm+(Vb[1]/bm)**2
LB3=Vb[3]/bm+3*Vb[2]*Vb[1]/bm**2+2*Vb[1]**3/bm**3
LB4=Vb[4]/bm+(4*Vb[3]*Vb[1]+3*Vb[2]**2)/bm**2+12*Vb[2]*Vb[1]**2/bm**3+6*Vb[1]**4/bm**4
E2,E3,E4=Vd[2]+LB2,Vd[3]+LB3,Vd[4]+LB4
# |x| minimum at left; bound F=36T+3/sqrt(T) below.
s1=F(108,100)
require('sqrt_T_R16',s1*s1<CEN-R16)
Fmin=36*(CEN-R16)-3/s1
Pmin=F(470)*Fmin
require('Pmin_R16',xreal_lower(CEN-R16)>470)
require('L50pp_nonzero_R16',Pmin-E2>8000)
# |x|<5000 and q=6sqrt T etc => |x'''|<2.5e6, |x''''|<2.2e7.
x3max=F(2500000);x4max=F(22000000)
# From |T|<=CEN+R16<149/100 and |T|>=CEN-R16>116/100:
# q=6sqrt T, q'=3/sqrt T, q''=-3/(2*T^(3/2)), q'''=9/(4*T^(5/2)).
require('X_jet_q_bounds',
        F(15,2)**2>36*(CEN+R16)
        and F(108,100)**2<CEN-R16)
require('X_third_bound',
        5000*(F(15,2)**3+3*F(15,2)*3+F(5,4))<x3max)
require('X_fourth_bound',
        5000*(F(15,2)**4+6*F(15,2)**2*3+3*3**2
              +4*F(15,2)*F(5,4)+F(8,5))<x4max)
Gout=(x4max+E4)/(Pmin-E2)+((x3max+E3)/(Pmin-E2))**2
require('G50_R16_lt_1e6',Gout<10**6)
require('A50_R16_lt_1000',(x3max+E3)/(Pmin-E2)<1000)
print('Exterior Lpp & G',float(Pmin-E2),float(Gout),flush=True)

# Exact model signed coeff bounds in the t-algebra, with Cauchy tails.
rG=A+H
Gmodel=l1_series(G,rG,K-3)+F(10**6)*(rG/R16)**(K-3)/(1-rG/R16)
Amid=F(AR.c[0].lo+AR.c[0].hi,2*SC)
Adev=l1_series(AR-PS(Amid),A,K-3)+F(1000)*(A/R16)**(K-3)/(1-A/R16)
require('signed_a_lower',Amid-Adev>F(37,5)+F(1,1000))
require('signed_a_upper',Amid+Adev<F(39,5)-F(1,1000))
require('signed_Gmodel_l1',Gmodel<F(7,2))
print('signed a midpoint/deviation',float(Amid),float(Adev),'Gmodel',float(Gmodel),flush=True)

# Model reciprocal and first two derivatives at rG; include infinite tails.
qmodel=[l1_series(invC.der(j),rG,K-j-2)+
        derivative_tail(F(1,8000),R16,rG,K-1,j)
        for j in (0,1,2)]
qratio=rG/R0
Dn={j:MD*factorial(j)/R0**j/(1-qratio)**(j+1) for j in (2,3,4)}
e0m=Dn[2]*qmodel[0]
e1m=Dn[3]*qmodel[0]+Dn[2]*qmodel[1]
e2m=Dn[4]*qmodel[0]+2*Dn[3]*qmodel[1]+Dn[2]*qmodel[2]
Gcor=e2m/(1-e0m)+e1m*e1m/(1-e0m)**2
require('Gamma_relative_E_small',e0m<F(1,100))
require('full_G_l1_lt_4',Gmodel+Gcor<F(4))
print('Gamma G correction',*[float(z) for z in (e0m,Gcor,Gmodel+Gcor)],flush=True)

# Real L'' and a=L'''/L'' from signed model+delta.
co0=F(CO.c[0].lo,SC)
co_var=l1_series(CO-PS(CO.c[0]),A,K-1)
Cmin=co0-co_var-derivative_tail(F(100000),R0,A,K+1,2)-2*MD/(R0-A)**2
require('full_Lpp_real_gt_63500',Cmin>63500)
Aratioerr=(F(39,5)*2*MD/(R0-A)**2+6*MD/(R0-A)**3)/Cmin
require('full_a_in_[7p4,7p8]',Amid-Adev-Aratioerr>F(37,5) and Amid+Adev+Aratioerr<F(39,5))
print('Cmin & a correction',float(Cmin),float(Aratioerr),flush=True)

# Nonlinear exponential-preconditioned inversion of L' in the Fock l1 algebra.
# a=L'''/L'', c=L'', omega(xi)=(L'(t+xi)-L'(t)-c/a*(exp(a*xi)-1))/c.
# omega is cubic, controlled by G=(log L'')''.
a0=F(37,5);a1=F(39,5);Gmax=F(4)
croot=F(251)
require('sqrt_c_lower',croot*croot<63500)
exponent=a1*H+Gmax*H*H/2
Exp=exp_hi(exponent)
Omega=Gmax*H**3/F(6)*Exp
Omegap=Gmax*H*H/F(2)*Exp
radius=a1*F(10)/croot+a1*Omega
require('inverse_log_radius_lt_1',radius<1)
logupper=sum(radius**n/F(n) for n in range(1,21))+radius**21/(F(21)*(1-radius))
invfixed=logupper/a0
invlip=Omegap/(1-radius)
require('inverse_Fock_l1_lt_11_200',invfixed<H)
require('inverse_Fock_contraction',invlip<F(1,10))
require('joint_tube_within_Gamma_disc',A+2*H<R0)
print('inverse Fock',float(invfixed),float(invlip),flush=True)

# Signed mixed G50 average, exact integral weights.
Nmodel=K-4
Dm=sum(get(G.c[j])*Wcoef(j) for j in range(Nmodel+1))
qG=(A+2*H)/R16
Dmtail=H**2*F(10**6)*qG**(Nmodel+1)/(1-qG)
require('signed_model_mixed_D',Dm+Dmtail<F(1,95))

# Full Gamma correction E= -delta''/L50'', with both high tails.
N=80
ivcoef=[get(invC.c[j]) for j in range(N+1)]
d2=[MD*F((j+1)*(j+2))/R0**(j+2) for j in range(N+1)]
ee=[sum(ivcoef[k]*d2[j-k] for k in range(j+1)) for j in range(N+1)]
invTail=F(1,8000)*(V/R16)**(N+1)/(1-V/R16)
d2tot=2*MD/R0**2/(1-V/R0)**3
isum=sum(ivcoef[j]*V**j for j in range(N+1))+invTail
d2partial=sum(d2[j]*V**j for j in range(N+1))
d2tail=d2tot-d2partial
Etot=sum(ee[j]*V**j for j in range(N+1))+invTail*d2tot+isum*d2tail
require('E_full_analytic_majorant_lt_half',Etot<F(1,2))
ff=[F(0)]+[ee[j]/(1-ee[0]) for j in range(1,N+1)]
ell=[F(0)]*(N+1)
for j in range(1,N+1):
    ell[j]=ff[j]+sum(F(k,j)*ell[k]*ff[j-k] for k in range(1,j))
Dd=sum(F((j+1)*(j+2))*ell[j+2]*Wcoef(j) for j in range(N-1))
# Exact infinite Cauchy tail: the two integrations of G retain Wcoef(j).
start=N-1
q0=A/V;q1=(A+H)/V;q2=(A+2*H)/V
Ddtail=( (A+2*H)**2*q2**start/(1-q2)
        -2*(A+H)**2*q1**start/(1-q1)
        +A**2*q0**start/(1-q0))/V**2
require('infinite_Ddtail_lt_1_10000',Ddtail<F(1,10000))
Dfull=Dm+Dmtail+Dd+Ddtail
require('FULL_THETA_MIXED_D_lt_11_1000',Dfull<F(11,1000))
Rnorm=25*(exp_hi(F(11,1000))-1)
Knorm=exp_hi(Rnorm)-1
require('FULL_THETA_HANKEL_ALL_100',Knorm<F(8,25))
print('D-model',float(Dm),'Dmodel-tail',float(Dmtail),'Dd',float(Dd),
      'Ddelta-infinite-tail',float(Ddtail),'Dfull',float(Dfull),'Kbound',float(Knorm),flush=True)
print('CERTIFIED [21/16,43/32] UNDER THE STATED SECTOR_GAMMA ANALYTIC LEMMAS',flush=True)
