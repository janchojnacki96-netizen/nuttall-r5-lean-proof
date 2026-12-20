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




# DIRECT MIXED CORRECTION: DO NOT APPLY CAUCHY TO THE FOURTH DERIVATIVE OF DELTA
from math import comb,prod
import time
CEN=F(81,64);A=F(1,64);H=F(1,16);r=A+2*H;s=A+H
RB=F(3,20); RE=F(4,25); ROUT=F(1,5)
MD=F(61,1_000_000) # exact previous input epsilon/(Re B50 - epsilon)<this
MB=F(330000)       # exact previous positive majorant B50 on ROUT
MR=F(2000)         # reference part L_ref-X on ROUT, proved below
MQ=F(5_000_000)
TSTAMP=time.time()
def check(name,condition):
 if not condition: raise AssertionError(name)
 print('PASS',name,flush=True)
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
def logup(y,N=45):
 assert 0<=y<1
 return sum(y**n/F(n) for n in range(1,N+1))+y**(N+1)/(F(N+1)*(1-y))
def loglow(y,N=45):
 assert 0<=y<1
 return sum(y**n/F(n) for n in range(1,N+1))
def geom_xlower(rr,sl):
 aa=CEN-rr
 assert sl**2<aa
 return pi_lo*sum(( (4*(aa*sl-F(3,8)*rr*rr/sl))**n/F(factorial(n)) for n in range(95)),Z)

print('BUILD GAMMA B50',flush=True)
B,x,u,k,T=build_B50(CEN)
DREF=471*u+60*T.log0()-(1-3/(2*x)).log0()+120*(1+119*k/x).log0()
L=x+DREF-B.log0()
CO=L.der(2);invC=CO.inv();AR=L.der(3)/CO
G=CO.log0().der(2)
X2=x.der(2)
PX=X2.inv()
e=(CO-X2)/X2
print('BUILT IN',time.time()-TSTAMP,flush=True)
# Two previously audited full-theta inputs; the independent Gamma
# tail calculation from S03_R_audit_5_4_to_41_32.py establishes
# |B-B50|<194/10^7 (1.94e-5). Here we recheck Re B50 independently.
prevgamma=F(194,10_000_000)
rbstat=realpart_certificate(B,RB,330000,Ngrid=1024)
check('ReB50_gt_8over25',rbstat[-1]>F(8,25))
check('delta_log_61e_minus6_from_prior_gamma',
      prevgamma/(F(8,25)-prevgamma)<MD)
print('ReB50_AUDITED',float(rbstat[-1]),flush=True)

# Geometric and exterior inputs of finite B50 (direct from prior audited lemma).
check('gamma_disks_nested', A+2*H<RB<RE<ROUT)
# The previously proved two-case model geometry is also checked here.
# Imaginary bounds on left/right slices of |T-CEN|<=1/5:
# left Re T <= CEN-9/50 gives |Im T| <= 11/125,
# right has |X|>270 and positive angle with kappa.
def coslo(v):return 1-v*v/2+v**4/24-v**6/720
xl=pi_lo*sum(((4*((CEN-ROUT)*F(1032,1000)-F(3,8)*(F(11,125))**2/F(1032,1000)))**j/F(factorial(j)) for j in range(90)),Z)
xr=pi_lo*sum(((4*((CEN-F(9,50))*F(1041,1000)-F(3,8)*ROUT**2/F(1041,1000)))**j/F(factorial(j)) for j in range(90)),Z)
angle_left=6*F(61,50)*F(11,125)+F(2,25)
angle_right=6*F(61,50)*ROUT+F(2,25)
check('outer_geometry_sqrt',F(61,50)**2>CEN+ROUT)
check('outer_geometry_left_im',F(11,125)**2>ROUT**2-F(9,50)**2)
check('model_denominator_gt260',
      coslo(angle_left)>0 and coslo(angle_right)>0 and
      xl*xl+F(119,2)**2+2*xl*F(119,2)*coslo(angle_left)>260**2 and xr>270)
check('theta_outer_lt23over100',1/(4*(CEN-ROUT)*F(1032,1000))<F(23,100))
check('Hamp_outer_lt51over50',1/(1-F(3,2)/200)<F(51,50))
check('B50_Mout_330000',positive_major(F(23,100),F(51,50),F(260))<MB)
check('x_outer_lower_200',geom_xlower(ROUT,F(103,100))>200)
check('DREF_outer_lt_2000',
      471*2+60+1+120*(119*F(3,5)/200)/(1-119*F(3,5)/200)<MR)
check('exp3_lt21',exp_hi(F(3))<21)
check('B50_0_gt_1p5',B.c[0].lo>F(3,2)*SC)

# Factor out exact signed cubic log B50, then bound a small analytic residual
logB=B.log0()
coeff=[logB.c[n] for n in range(1,4)]
pnorm=sum(get(coeff[j-1])*ROUT**j for j in (1,2,3))
check('signed_cubic_exponent_outer_lt3',pnorm<3)
check('normalized_B50_outer_lt_5_million',MB*21/F(3,2)+1<MQ)
poly=PS([I(0)]+[-coeff[j-1] if j<=3 else I(0) for j in range(1,K+1)])
S=B*poly.exp0()/PS(B.c[0])-1
SB=[bound_deg(S,j,RE,MQ,ROUT,K) for j in range(5)]
check('normalized_B_residual_lt_half',SB[0]<F(1,2))
print('S_BOUNDS',*[float(t) for t in SB],flush=True)
C=1-SB[0]

# Exactly signed derivative bounds for the whole log B50, no gamma tail here.
P2=2*get(coeff[1])+6*get(coeff[2])*RE
P3=6*get(coeff[2])
LGB2=P2+SB[2]/C+(SB[1]/C)**2
LGB3=P3+SB[3]/C+3*SB[2]*SB[1]/C**2+2*(SB[1]/C)**3
LGB4=(SB[4]/C+(4*SB[3]*SB[1]+3*SB[2]**2)/C**2
      +12*SB[2]*SB[1]**2/C**3+6*SB[1]**4/C**4)
REF={j:bound_deg(DREF,j,RE,MR,ROUT,K) for j in (2,3,4)}
print('DREF_2_3_4',*[float(REF[j]) for j in (2,3,4)],flush=True)
print('LOGB_2_3_4',*[float(j) for j in (LGB2,LGB3,LGB4)],flush=True)

# Exterior nonvanishing via the preconditioned X'' (not independent P bound).
Xlo=geom_xlower(RE,F(105,100))
a=CEN-RE
Pmin=Xlo*36*a  # Re (3/sqrt(T))>0, 36 Re T>36a
check('Xpp_abs_gt_12000',Pmin>12000)
check('X_abs_upper_5000',4*exp_hi(7)<5000 and (CEN+RE)**3<F(7,4)**2)
X3=F(5000)*(8**3+3*8*3+2)
X4=F(5000)*(8**4+6*8**2*3+3*3**2+4*8*2+3)
eout=(REF[2]+LGB2)/Pmin
print('X_AND_e_EXT',float(Xlo),float(Pmin),float(eout),flush=True)
check('e_abs_lt_quarter_on_RE',eout<F(1,4))
ML=Pmin*(1-F(1,4))
L3=X3+REF[3]+LGB3
L4=X4+REF[4]+LGB4
MG=L4/ML+(L3/ML)**2
print('G_EXT',float(MG),flush=True)
check('G50_external_lt_110000',MG<110000)
M_G=F(110000)

# Correct all-order coefficient bound for e and 1/X'' from Cauchy at R_e.
# Since CO is only known to h^(K-2), missing BASE indices start at K-1.
Me=F(1,4); Mp=F(1,12000)
NE=K-2;NTAIL=K-1

def ev(z,j,v,M):
 return l1der(z,j,v,NE-j)+tail(M,RE,v,NTAIL,j)

def plus(v):
 px0,px1,px2=[ev(PX,j,v,Mp) for j in (0,1,2)]
 e0,e1,e2=[ev(e,j,v,Me) for j in (0,1,2)]
 check('e_l1_below_one_'+str(v),e0<1)
 v0=1/(1-e0)
 v1=e1*v0**2
 v2=e2*v0**2+2*e1*e1*v0**3
 p0=px0*v0
 p1=px1*v0+px0*v1
 p2=px2*v0+2*px1*v1+px0*v2
 d0=2*MD/RB**2/(1-v/RB)**3
 d1=6*MD/RB**3/(1-v/RB)**4
 d2=24*MD/RB**4/(1-v/RB)**5
 E0=d0*p0
 E1=d1*p0+d0*p1
 E2=d2*p0+2*d1*p1+d0*p2
 check('E_lt_one_'+str(v),E0<1)
 F2=E2/(1-E0)+E1**2/(1-E0)**2
 return (E0,F2,p0,e0)
plusA=plus(A); plusS=plus(s); plusR=plus(r)
print('PLUS_A_S_R',*[tuple(float(v) for v in x) for x in (plusA,plusS,plusR)],flush=True)
# The function -log(1-Eplus(z)) has a Taylor series with nonnegative coefficients.
# Weighted mixed-difference upper = Fplus(r)-2 Fplus(s)+Fplus(A).
Fmixed=(logup(plusR[0])-2*loglow(plusS[0])+logup(plusA[0]))
print('FULL_F_MIXED_WEIGHTED',float(Fmixed),flush=True)
check('direct_F_mixed_lt_1_100',Fmixed<F(1,100))

# Signed G50 integrated over two variables; exact low-index W and infinite tail.
def W(j):
 return (r**(j+2)-2*s**(j+2)+A**(j+2))/F((j+1)*(j+2))
Dm=sum(get(G.c[j])*W(j) for j in range(K-3)) # known through K-4
GT=H**2*M_G*(r/RE)**(K-3)/(1-r/RE)
print('D_MODEL_AND_TAIL',float(Dm),float(GT),flush=True)
Dtot=Dm+GT+Fmixed
print('D_TOTAL',float(Dtot),flush=True)
check('D_lt_1_40',Dtot<F(1,40))
check('D_lt_9over500',Dtot<F(9,500))

# Inversion: combine c,a at LEFT endpoint rather than independent worst values.
# Full correction gamma via all-order delta'' for c, delta''' for a.
modelLppMax=X3+REF[2]+LGB2 # overestimate for Cauchy L'' tail
# For c(t), L'' Taylor known through K-2; tail via exterior bound |L''|<M_LPP.
MLPP=F(500000)
check('L50pp_external_lt_500000',5000*(8**2+3)+REF[2]+LGB2<MLPP)
C0=F(CO.c[0].lo,SC)
Cvar=sum(get(CO.c[j])*A**j for j in range(1,K-1))
Ctail=tail(MLPP,RE,A,K-1,0)
Cmin=C0-Cvar-Ctail-2*MD/RB**2/(1-A/RB)**3
print('Cmin',float(Cmin),flush=True)
check('coarse_c_gt_200_squared',Cmin>200*200)
# a(t) signed evaluation at left and on whole interval, with outer tail.
Ma=L3/ML
AR0=F(AR.c[0].lo,SC)
AR0u=F(AR.c[0].hi,SC)
Adev=sum(get(AR.c[j])*A**j for j in range(1,K-2))+tail(Ma,RE,A,K-2,0)
# conservative signed endpoint interval, exact coefficient midpoint/radius arithmetic
Tleft=sum((F(AR.c[j].lo,SC)*(-A)**j if j%2==0 else F(AR.c[j].hi,SC)*(-A)**j)
          for j in range(K-2))-tail(Ma,RE,A,K-2,0)
TleftHi=sum((F(AR.c[j].hi,SC)*(-A)**j if j%2==0 else F(AR.c[j].lo,SC)*(-A)**j)
          for j in range(K-2))+tail(Ma,RE,A,K-2,0)
# full a - model a: delta correction using real c lower and model |a| bound
D2A=2*MD/RB**2/(1-A/RB)**3
D3A=6*MD/RB**3/(1-A/RB)**4
Adiff=(D3A+(AR0u+Adev)*D2A)/Cmin
print('A_MODEL_AND_LEFT',float(AR0),float(Adev),float(Tleft),float(TleftHi),float(Adiff),flush=True)
check('full_a_all_between_7_and_8',AR0-Adev-Adiff>7 and AR0u+Adev+Adiff<8)
Cleft=sum((F(CO.c[j].lo,SC)*(-A)**j if j%2==0 else F(CO.c[j].hi,SC)*(-A)**j) for j in range(K-1))-tail(MLPP,RE,A,K-1,0)-D2A
print('C_LEFT',float(Cleft),flush=True)
check('c_increasing_min_at_left_and_left_gt_201p6sq',Cleft>F(1008,5)**2)
check('full_a_left_between_7p30_and_7p32',Tleft-Adiff>F(730,100) and TleftHi+Adiff<F(732,100))
# G at A+H, mixed correction computed via coefficient majorants (not Cauchy on delta^(4)).
GS=l1der(G,0,s,K-4)+M_G*(s/RE)**(K-3)/(1-s/RE)+plusS[1]
print('G_small_norm',float(GS),flush=True)
check('G_full_on_AplusH_lt_5',GS<5)
# On real t, a>7 and |G|<5<a^2/2; hence f(t) = -log(1-10a/sqrt c)/a decreases with t.
root=F(1008,5)
ql=F(732,100)*10/root
fl=logup(ql)/F(730,100)
EX=exp_hi(8*H+5*H*H/2)
Omega=5*H**3/F(6)*EX
Omegap=5*H*H/2*EX
rad=8*10/root+8*Omega
print('INVERSE',float(fl),float(Omega),float(rad),float(fl+Omega/(1-rad)),float(Omegap/(1-rad)),flush=True)
check('inverse_radius_less_one',rad<1)
check('inverse_ball_via_monotone_log_term',fl+Omega/(1-rad)<H)
check('inverse_contract',Omegap/(1-rad)<F(1,10))
# Final finite-dimensional signature comparison.
# D<1/40 implies |R|<25/39; use exact exp upper for K-J.
check('operator_norm_lt_one',exp_hi(F(25,39))<2)
check('operator_norm_lt_3over5',exp_hi(F(225,491))<F(8,5))
print('CERTIFIED CONDITIONAL ON PRIOR FIXED_ETA GAMMA/SECTOR LEMMAS',flush=True)
