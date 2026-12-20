#!/usr/bin/env python3
"""S03/R: j<=63, rational Laguerre--Hermite parity-Schur check.
Full theta; alpha=3/2, m=120, 2<=t<=43/16.
No external packages, no mesh in t. Includes first unpassed rank j=64.
The script verifies the rational inequalities; the analytic premises are
proved in the accompanying explanation, not by interval integration.
"""
import sys
from fractions import Fraction as F
from math import comb, factorial, isqrt
from functools import lru_cache
sys.set_int_max_str_digits(0)

N, M, L = 64, 126, 2150
XMIN, XMAX = 250000, 400000000
SCALE, PREC, WSCALE = 10**240, 10**24, 10**36
Z, U = F(0), F(1)

def check(name, cond):
    if not cond: raise AssertionError(name)
    print('PASS', name, flush=True)
def cq(n,d):return (n+d-1)//d
def cf(q):return cq(q.numerator,q.denominator)

# Global rational constants and the real parameter strip
elo, ehi = F(2718,1000), F(11,4)
check('e_lower',sum((F(1,factorial(k)) for k in range(8)),Z)>elo)
check('e_upper',F(8,3)+F(5,96)<ehi)
check('sqrt2_lower',F(707,500)**2<2)
check('u_lower',8*F(707,500)>=11+F(39,125))
check('u_upper',F(43,16)**3 < F(9,2)**2)
atan5=sum(((-1)**k*F(1,(2*k+1)*5**(2*k+1)) for k in range(6)),Z)
check('pi_lower',16*atan5-F(4,239)>F(157,50))
xl=F(157,50)*elo**11*sum((F(39,125)**k/factorial(k) for k in range(4)),Z)
check('x_min',xl>XMIN)
check('x_max',4*ehi**18<XMAX)
eta=F(L,1)/(6*F(11,4)*XMIN)
rmax=1+eta/2
Xi=1/(1-F(L)*rmax/XMIN)
amax=F(1,33); amin=F(1,55);wmax=F(3,500000)
check('rmax',rmax<F(1001,1000))
check('amin',54*(1+eta)**2<55)
check('Xi',Xi<F(101,100))

# X^(k)=X p^k B_k(a), B_1=1.
B=[1]; Bb=[0]*(M+1);Bb[1]=U;B6=None
for k in range(2,M+1):
    out=[0]*(len(B)+2)
    for i,c in enumerate(B):
        out[i]+=c;out[i+1]+=(k-1)*c
        if i:out[i+1]-=3*i*c
    while out and not out[-1]:out.pop()
    B=out
    if k==6:B6=B[:]
    Bb[k]=sum((abs(c)*amax**i for i,c in enumerate(B)),Z)
check('B6',B6==[1,15,25,0,-35,105])

# S_k = N_k/(1-w)^(k+1), 4*N_k integer polynomial.
num={(0,0):9,(0,1):-5};amp=[]
for k in range(M+1):
    da=max(a for a,w in num);dw=max(w for a,w in num)
    value=sum(abs(c)*33**(da-a)*3**w*500000**(dw-w)
              for (a,w),c in num.items())
    amp.append(F(value*500000**(k+1),4*33**da*500000**dw*499997**(k+1)))
    nxt={}
    def add(a,w,v):nxt[(a,w)]=nxt.get((a,w),0)+v
    for (a,w),v in num.items():
        q=(k+1-3*a)*v
        add(a+1,w,q);add(a+1,w+1,-q)
        add(a,w+1,-(k+1)*v)
        if w:add(a,w,-w*v);add(a,w+1,w*v)
    num={key:v for key,v in nxt.items() if v}
C={k:Xi*rmax**k*Bb[k]+rmax**k*amp[k-1]/XMIN
   for k in range(2,M+1)}
C2=F(26,25); C3,C4,C5,C6=(C[i] for i in range(3,7))
Cfirst=F(113,50);nu0=F(509,500)
Wmax=F(1000011,1000000);A0min=F(969,1000)
check('C2',C[2]<C2)
check('nu_lower',(1-F(3,XMIN))*(1+amin)>nu0)
check('slope',F(9,4)+wmax/(1-wmax)<Cfirst)
check('center_mu',(Cfirst+120*C2)/500<1)
check('Wmax',1/(1-Cfirst**2/(2*nu0*XMIN))<Wmax)

# Gamma cutoff: Chernoff bound, integral and endpoint IBP
T=elo**(120-L)*F(L,120)**120
check('T_lt_1e720',T<F(1,10**720))
check('tilted_gamma_tail',(1-Cfirst*F(L,120*XMIN))**(-120)<2)
check('rho_at_L_le_T',F(120**120,L*factorial(119))/elo**120<1)
afar=F(11,10)
check('density_derivative_factor',1+F(119,L)<afar)
Lfar=2*sum((afar**q for q in range(M)),Z)+2*afar**M
check('far_IBP',Lfar<10**7)

# Endpoint derivatives of W_1 at y=L; positive Bell recursion.
BELL_SCALE=10**220
Lj=[0,cf(BELL_SCALE*(Cfirst+C2*L)/XMIN)]
Lj.extend(cf(BELL_SCALE*C[k]/XMIN**(k-1)) for k in range(2,M+1))
bell=[BELL_SCALE]
for n in range(1,M):
    bell.append(cq(sum(comb(n-1,k-1)*bell[n-k]*Lj[k]
                       for k in range(1,n+1)),BELL_SCALE))
check('endpoint_bell_lt_2',all(Wmax*v<2*BELL_SCALE for v in bell))

# Cauchy circle |y|=1: sum_{n>=2} sup|W_n(y)| < exp(-2x).
# For p>=120 the IBP boundary term is:
# sum_{d=0}^{p-120} binom(119+d,119)*W_n^(p-120-d)(0).
def boundary(p):
    if p<120:return 0
    return sum(comb(119+d,119)*factorial(p-120-d)
               for d in range(p-119))
BMAX=max(boundary(p) for p in range(M+1))
check('boundary_d_le_6',BMAX<10**11)
check('all_theta_jets_lt_1e1500',
      (64*2**M+BMAX)*10**1500<2**XMIN)

# Lower normalization: W_1(0)=1, ell'_1(0)>0.
def rising(k):
    v=1
    for j in range(k):v*=120+j
    return v
check('A0_gt_969_over_1000',
      1-C2*rising(2)/F(2*XMIN)-T>A0min)

# Centered moments of Gamma(120,1), and |Z|^p Cauchy majorants
@lru_cache(None)
def cm(n):
    if n==0:return 1
    return 120*sum(comb(n-1,k-1)*factorial(k-1)*cm(n-k)
                   for k in range(2,n+1))
@lru_cache(None)
def am(n):
    if n%2==0:return cm(n)
    v=cm(n-1)*cm(n+1); r=isqrt(v)
    return r if r*r==v else r+1
check('central_moments',cm(2)==120 and cm(3)==240
      and cm(4)==43920 and am(3)==2296)
check('centered_tail_Z1_Z3',
      4*(rising(3)*F(L,120)**3+120**3)<10**15)

# Generic coefficient majorant using factorization:
# exp(Z(a z+b z²)) exp(sum_{k>=3} c_k z^k), Z=|Y-120|.
alpha=cf(SCALE*C2/500); beta=cf(SCALE*C3/(2*XMIN))
ap=[SCALE];bp=[SCALE]
for k in range(1,M+1):
    ap.append(cq(ap[-1]*alpha,SCALE))
    bp.append(cq(bp[-1]*beta,SCALE))
facts=[factorial(k) for k in range(M+1)]
h=[]
for n in range(M+1):
    h.append(sum(cq(ap[n-2*j]*bp[j]*am(n-j),
                    SCALE*facts[n-2*j]*facts[j])
                 for j in range(n//2+1)))
c=[0]*(M+1)
for k in range(3,M+1):
    c[k]=cf(SCALE*C[k]/(facts[k]*500**(k-2)))
e=[SCALE]+[0]*M
for n in range(1,M+1):
    e[n]=cq(sum(k*c[k]*e[n-k] for k in range(3,n+1)),n*SCALE)
ratio=Wmax/A0min
b=[0]*(M+1)
for n in range(1,M+1):
    v=sum(cq(e[k]*h[n-k],SCALE) for k in range(n+1))
    b[n]=cf(ratio*v)

# Signed correlations from EZ=0 and EZ^3=240.
# Tail contributions from Y>L bounded with Chernoff moments,
# hence at most 10^15*T for |Z| and |Z|^3.
EWZ=(Wmax*((Cfirst+120*C2)*am(2)+C2*am(3))/XMIN
     +Wmax*10**15*T)
EWZ3=(Wmax*(abs(cm(3))
      +((Cfirst+120*C2)*am(4)+C2*am(5))/XMIN)
      +Wmax*10**15*T)
b2=(Wmax*C2**2*am(2)/XMIN+C3*EWZ/XMIN
    +Wmax*C4*am(2)/(2*XMIN**2))/(2*A0min)
UT3=C2**3*C3*EWZ3/XMIN**2 +Wmax*(F(3,2)*C2**2*C3**2
     +C2**3*C4)*am(4)/XMIN**3
b4=(Wmax*(C2**4*am(4)+6*C2**2*C3*am(3)+3*C3**2*am(2))/XMIN**2
    +4*(C2*C3*EWZ/XMIN
       +Wmax*(C3**2/2+C2*C4)*am(2)/XMIN**2)
    +Wmax*C4/XMIN)/(24*A0min)
# Bell_6(U,V,T3,T4,T5,T6); preserve the sign in E[W U^3 T3].
terms=[
    C2**6*am(6)/XMIN**3,
    15*C2**4*C3*am(5)/XMIN**3,
    20*UT3/Wmax,
    45*C2**2*C3**2*am(4)/XMIN**3,
    15*C2**2*C4*am(2)/XMIN**2,
    60*C2*C3**2*am(2)/XMIN**2,
    6*C2*C5*am(1)/XMIN**2,
    15*C3**3*am(3)/XMIN**3,
    15*C3*C4*am(1)/XMIN**2,
    10*C3**2/XMIN,
    C6/XMIN**2]
b6=Wmax*sum(terms)/(720*A0min)
old=[F(b[k],SCALE) for k in (2,4,6)]
for k,lim in [(2,b2),(4,b4),(6,b6)]:
    b[k]=min(b[k],cf(SCALE*lim))
check('signed_b2',F(b[2],SCALE)<F(27,100000))
check('signed_b4',F(b[4],SCALE)<F(31,10**8))
check('signed_b6',F(b[6],SCALE)<F(701,10**10))
print('b6 OLD/NEW',format(float(old[2]),'.15g'),
      format(float(F(b[6],SCALE)),'.15g'))

# Exact-rational upper majorant for the same-parity Hermite blocks.
@lru_cache(None)
def rsqrt(i,j):
    v=facts[i]*facts[j]; r=isqrt(v)
    return r if r*r==v else r+1
A=[[0]*N for _ in range(N)]
for i in range(N):
    for j in range(i,N):
        if (i-j)%2:continue
        root=rsqrt(i,j); v=0
        for q in range(min(i,j)+1):
            k=i+j-2*q
            if k:
                v+=cq(PREC*root*comb(k,i-q)*b[k]*500**(k//2),
                      SCALE*facts[q]*509**(k//2))
        A[i][j]=A[j][i]=v

# Far Gamma and full-theta tails AFTER Hermite-Laguerre congruence
CB=10**60
check('Hermite_coeff_sum_bound',all(
    F(facts[i])*ehi**35/F(5**i)<CB for i in range(N)))
TSCALE=F(2*N*CB**2*XMAX**(N-1),1)/A0min
EGamma=TSCALE*Lfar*T
ETheta=TSCALE*F(1,10**1500)
check('Gamma_tail_after_congruence',EGamma<F(1,10**60))
check('theta_tail_after_congruence',ETheta<F(1,10**820))
tail=EGamma+ETheta

# Weighted row test, exact rational Collatz certificate.
def schur(indices):
    weights=[1]*len(indices)
    for _ in range(500):
        z=[sum(A[i][j]*weights[jj] for jj,j in enumerate(indices))
           for i in indices]
        v=max(z)
        nxt=[max(1,cq(s*WSCALE,v)) for s in z]
        if nxt==weights:break
        weights=nxt
    q=[F(sum(A[i][j]*weights[jj] for jj,j in enumerate(indices)),
         PREC*weights[ii]) for ii,i in enumerate(indices)]
    return min(q),max(q)

lo_even,up_even=schur(list(range(0,63,2)))
lo_odd,up_odd=schur(list(range(1,63,2)))
check('rank63_even_reserve',1-up_even-tail>F(21,2000))
check('rank63_odd_reserve',1-up_odd-tail>F(27,400))
lo64,up64=schur(list(range(1,64,2)))
check('rank64_odd_majorant_exceeds_one',lo64>F(26,25))
print('EVEN_UPPER_63',format(float(up_even),'.15g'))
print('ODD_UPPER_63',format(float(up_odd),'.15g'))
print('EVEN_RESERVE_63',format(float(1-up_even-tail),'.15g'))
print('ODD_RESERVE_63',format(float(1-up_odd-tail),'.15g'))
print('ODD_LOWER_64',format(float(lo64),'.15g'))
print('CERTIFIED_UP_TO_63_UNDER_ANALYTIC_LEMMAS')
