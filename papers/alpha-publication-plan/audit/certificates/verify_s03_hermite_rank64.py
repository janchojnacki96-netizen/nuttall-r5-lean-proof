#!/usr/bin/env python3
"""S03/R: uniform Hermite-Schur test, ranks 1..64.
Full theta, alpha=3/2, m=120, 2 <= t <= 43/16.
Exact rational/integer tests; no external packages.
"""
import sys
from fractions import Fraction as F
from math import comb, factorial, isqrt
from functools import lru_cache

sys.set_int_max_str_digits(0)

N, M, L = 64, 126, 2150
XMIN, XMAX = 257400, 400000000
SCALE, PREC, WSCALE = 10**240, 10**24, 10**36
Z, U = F(0), F(1)

def check(name, condition):
    assert condition, name
    print("PASS", name, flush=True)

def cq(n, d):
    return (n+d-1)//d

def cf(q):
    return cq(q.numerator, q.denominator)

# 1. Exact global parameter bounds.
elo, ehi = F(2718,1000), F(11,4)

check("e_lower",
    sum((F(1,factorial(k)) for k in range(8)),Z)>elo)
check("e_upper",F(8,3)+F(5,96)<ehi)
check("sqrt2_lower",F(707,500)**2<2)
check("u_lower",8*F(707,500)>=11+F(39,125))
check("u_upper",F(43,16)**3<F(9,2)**2)

atan5=sum(
    ((-1)**k*F(1,(2*k+1)*5**(2*k+1))
     for k in range(6)),Z)
check("pi_lower",16*atan5-F(4,239)>F(157,50))

# Sharper x(2) lower bound via Machin + exp series.
slo=F(141421356,100000000)
check("sqrt2_sharp",slo*slo<2)

pi_lo=(
    16*sum(
        ((-1)**k*F(1,(2*k+1)*5**(2*k+1))
         for k in range(12)),Z)
    -4*sum(
        ((-1)**k*F(1,(2*k+1)*239**(2*k+1))
         for k in range(11)),Z)
)
check("pi_sharp",pi_lo>F(314159,100000))

ylo=8*slo
xl=pi_lo*sum(
    (ylo**k/factorial(k) for k in range(36)),Z)

check("x_min",xl>XMIN)
check("x_max",4*ehi**18<XMAX)

eta=F(L)/(6*F(11,4)*XMIN)
rmax=1+eta/2
Xi=1/(1-F(L)*rmax/XMIN)
amax=F(1,33)
amin=F(1,55)
wmax=F(3,500000)

check("rmax",rmax<F(1001,1000))
check("amin",54*(1+eta)**2<55)
check("Xi",Xi<F(101,100))

# 2. Exact derivatives of X:
# X^(k) = X*p^k*B_k(a).
B=[1]
Bb=[0]*(M+1)
Bb[1]=U
B6=None

for k in range(2,M+1):
    out=[0]*(len(B)+2)
    for i,c in enumerate(B):
        out[i]+=c
        out[i+1]+=(k-1)*c
        if i:
            out[i+1]-=3*i*c
    while out and not out[-1]:
        out.pop()
    B=out
    if k==6:
        B6=B[:]
    Bb[k]=sum((abs(c)*amax**i
               for i,c in enumerate(B)),Z)

check("B6",B6==[1,15,25,0,-35,105])

# 3. Amplitude logarithmic derivatives:
# S_k = N_k(a,w)/(1-w)^(k+1).
# The integer dictionary stores 4*N_k.
num={(0,0):9,(0,1):-5}
amp=[]

for k in range(M+1):
    da=max(a for a,w in num)
    dw=max(w for a,w in num)
    value=sum(
        abs(c)*33**(da-a)*3**w*500000**(dw-w)
        for (a,w),c in num.items()
    )
    amp.append(F(
        value*500000**(k+1),
        4*33**da*500000**dw*499997**(k+1)
    ))
    nxt={}
    def add(a,w,v):
        nxt[(a,w)]=nxt.get((a,w),0)+v

    for (a,w),v in num.items():
        q=(k+1-3*a)*v
        add(a+1,w,q)
        add(a+1,w+1,-q)
        add(a,w+1,-(k+1)*v)
        if w:
            add(a,w,-w*v)
            add(a,w+1,w*v)
    num={key:v for key,v in nxt.items() if v}

C={
    k:Xi*rmax**k*Bb[k]+rmax**k*amp[k-1]/XMIN
    for k in range(2,M+1)
}
C2=F(26,25)
C3,C4,C5,C6=(C[i] for i in range(3,7))
Cfirst=F(113,50)
nu0=F(509,500)
Wmax=F(1000011,1000000)
A0min=F(969,1000)

check("C2",C[2]<C2)
check("nu_lower",
      (1-F(3,XMIN))*(1+amin)>nu0)
check("slope",
      F(9,4)+wmax/(1-wmax)<Cfirst)
check("center_mu",
      (Cfirst+120*C2)/500<1)
check("Wmax",
      1/(1-Cfirst**2/(2*nu0*XMIN))<Wmax)

# 4. Gamma far tail.
T=elo**(120-L)*F(L,120)**120
check("Gamma_tail",T<F(1,10**720))
check("tilted_Gamma_tail",
      (1-Cfirst*F(L,120*XMIN))**(-120)<2)
check("rho_at_L",
      F(120**120,L*factorial(119))/elo**120<1)

afar=F(11,10)
check("density_derivatives",
      1+F(119,L)<afar)

Lfar=(
    2*sum((afar**q for q in range(M)),Z)
    +2*afar**M
)
check("far_IBP",Lfar<10**7)

# Boundary derivative Bell recursion.
BELL_SCALE=10**220
Lj=[0,cf(BELL_SCALE*(Cfirst+C2*L)/XMIN)]
Lj.extend(
    cf(BELL_SCALE*C[k]/XMIN**(k-1))
    for k in range(2,M+1)
)
bell=[BELL_SCALE]

for n in range(1,M):
    bell.append(cq(
        sum(
            comb(n-1,k-1)*bell[n-k]*Lj[k]
            for k in range(1,n+1)
        ),
        BELL_SCALE
    ))
check("endpoint_Bell",
      all(Wmax*v<2*BELL_SCALE for v in bell))

# 5. Entire theta tail n>=2, including boundary jets.
# Cauchy on |y|=1:
# |W_ge2^(q)(0)| <= q! exp(-2x).
def boundary(p):
    if p<120:
        return 0
    return sum(
        comb(119+d,119)*factorial(p-120-d)
        for d in range(p-119)
    )

BMAX=max(boundary(p) for p in range(M+1))
check("boundary_terms",BMAX<10**11)
check("all_theta_jets",
      (64*2**M+BMAX)*10**1500<2**XMIN)

# 6. Positive normalization F(0).
def rising(k):
    v=1
    for j in range(k):
        v*=120+j
    return v

check("A0_positive",
      1-C2*rising(2)/F(2*XMIN)-T>A0min)

# 7. Exact centered moments of Gamma(120,1).
@lru_cache(None)
def cm(n):
    if n==0:
        return 1
    return 120*sum(
        comb(n-1,k-1)*factorial(k-1)*cm(n-k)
        for k in range(2,n+1)
    )

@lru_cache(None)
def am(n):
    if n%2==0:
        return cm(n)
    v=cm(n-1)*cm(n+1)
    r=isqrt(v)
    return r if r*r==v else r+1

check("central_moments",
      cm(2)==120 and cm(3)==240
      and cm(4)==43920 and am(3)==2296)
check("centered_tail",
      4*(rising(3)*F(L,120)**3+120**3)<10**15)

# 8. Generic Hermite coefficient majorants.
alpha=cf(SCALE*C2/500)
beta=cf(SCALE*C3/(2*XMIN))
ap=[SCALE]
bp=[SCALE]

for k in range(1,M+1):
    ap.append(cq(ap[-1]*alpha,SCALE))
    bp.append(cq(bp[-1]*beta,SCALE))

facts=[factorial(k) for k in range(M+1)]
h=[]
for n in range(M+1):
    h.append(sum(
        cq(
            ap[n-2*j]*bp[j]*am(n-j),
            SCALE*facts[n-2*j]*facts[j]
        )
        for j in range(n//2+1)
    ))

c=[0]*(M+1)
for k in range(3,M+1):
    c[k]=cf(SCALE*C[k]/(
        facts[k]*500**(k-2)
    ))

e=[SCALE]+[0]*M
for n in range(1,M+1):
    e[n]=cq(
        sum(k*c[k]*e[n-k]
            for k in range(3,n+1)),
        n*SCALE
    )

ratio=Wmax/A0min
b=[0]*(M+1)
for n in range(1,M+1):
    v=sum(cq(e[k]*h[n-k],SCALE)
          for k in range(n+1))
    b[n]=cf(ratio*v)

# 9. Previously established signed correlations b2,b4,b6.
EWZ=(
    Wmax*((Cfirst+120*C2)*am(2)+C2*am(3))/XMIN
    +Wmax*10**15*T
)
EWZ3=(
    Wmax*(abs(cm(3))
      +((Cfirst+120*C2)*am(4)+C2*am(5))/XMIN)
    +Wmax*10**15*T
)

b2=(
    Wmax*C2**2*am(2)/XMIN
    +C3*EWZ/XMIN
    +Wmax*C4*am(2)/(2*XMIN**2)
)/(2*A0min)

UT3=(
    C2**3*C3*EWZ3/XMIN**2
    +Wmax*(F(3,2)*C2**2*C3**2
            +C2**3*C4)*am(4)/XMIN**3
)

b4=(
    Wmax*(
        C2**4*am(4)
        +6*C2**2*C3*am(3)
        +3*C3**2*am(2)
    )/XMIN**2
    +4*(
        C2*C3*EWZ/XMIN
        +Wmax*(C3**2/2+C2*C4)*am(2)/XMIN**2
    )
    +Wmax*C4/XMIN
)/(24*A0min)

# Positive bounds for the 11 terms in Bell_6.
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
    C6/XMIN**2
]

# 10. NEW: centered third jet with full W normalization.
ucmin=F(14,5)
rc=1+F(10)/(ucmin*XMIN)

G3bound=(
    (1+3*F(3,100)+amp[2]/XMIN)
    *rc**3/(1-F(120)*rc/XMIN)
)
G3=F(1091,1000)

check("centered_T3_bound",G3bound<G3)

Wnorm=Wmax/A0min
T3square=(
    G3**2
    +2*G3*C4*Wnorm*am(1)/XMIN
    +C4**2*Wnorm*am(2)/XMIN**2
)/XMIN

b6_old=Wmax*sum(terms)/(720*A0min)
b6=(
    b6_old
    -Wnorm*10*C3**2/(720*XMIN)
    +10*T3square/720
)
check("T3_square_improves_b6",b6<b6_old)
check("b6_sharp",b6<F(6464,10**11))

for k,lim in [(2,b2),(4,b4),(6,b6)]:
    b[k]=min(b[k],cf(SCALE*lim))

check("signed_b2",F(b[2],SCALE)<F(27,100000))
check("signed_b4",F(b[4],SCALE)<F(31,10**8))

# 11. Nonnegative matrix majorant: only equal parity.
@lru_cache(None)
def rsqrt(i,j):
    v=facts[i]*facts[j]
    r=isqrt(v)
    return r if r*r==v else r+1

A=[[0]*N for _ in range(N)]
for i in range(N):
    for j in range(i,N):
        if (i-j)%2:
            continue
        root=rsqrt(i,j)
        v=0
        for q in range(min(i,j)+1):
            k=i+j-2*q
            if k:
                v+=cq(
                    PREC*root*comb(k,i-q)
                    *b[k]*500**(k//2),
                    SCALE*facts[q]*509**(k//2)
                )
        A[i][j]=A[j][i]=v

# 12. Both tails AFTER congruence and normalization.
CB=10**60
check("Hermite_coefficient_bound",all(
    F(facts[i])*ehi**35/F(5**i)<CB
    for i in range(N)
))

TSCALE=F(
    2*N*CB**2*XMAX**(N-1)
)/A0min

EGamma=TSCALE*Lfar*T
ETheta=TSCALE*F(1,10**1500)
check("Gamma_after_congruence",
      EGamma<F(1,10**60))
check("theta_after_congruence",
      ETheta<F(1,10**820))
tail=EGamma+ETheta

# 13. Exact Collatz/weighted Schur certificates.
def schur(indices):
    weights=[1]*len(indices)
    for _ in range(500):
        z=[
            sum(
                A[i][j]*weights[jj]
                for jj,j in enumerate(indices)
            )
            for i in indices
        ]
        v=max(z)
        nxt=[
            max(1,cq(s*WSCALE,v))
            for s in z
        ]
        if nxt==weights:
            break
        weights=nxt

    q=[
        F(
            sum(
                A[i][j]*weights[jj]
                for jj,j in enumerate(indices)
            ),
            PREC*weights[ii]
        )
        for ii,i in enumerate(indices)
    ]
    return min(q),max(q)

_,up_even=schur(list(range(0,64,2)))
_,up_odd=schur(list(range(1,64,2)))

check("rank64_even",
      up_even+tail<F(933,1000))
check("rank64_odd",
      up_odd+tail<F(990043,10**6))

print("B6_NEW",format(float(b6),".15g"))
print("B8_BOUND",format(float(F(b[8],SCALE)),".15g"))
print("EVEN_UPPER",format(float(up_even),".15g"))
print("ODD_UPPER",format(float(up_odd),".15g"))
print("EVEN_RESERVE",
      format(float(1-up_even-tail),".15g"))
print("ODD_RESERVE",
      format(float(1-up_odd-tail),".15g"))
print("CERTIFIED_RANK_64_UNDER_ANALYTIC_LEMMAS")
