#!/usr/bin/env python3
"""S03/R: parity Hermite-Schur, full theta, direct jets and parity.
alpha=3/2, m=120, 551/256<=t<=43/16.
No t-subdivision, no external packages.
"""
from fractions import Fraction as F
from math import comb, factorial, isqrt
from functools import lru_cache

N, M = 100, 198
YM, XMIN, XMAX = 3400, 960500, 400000000
ONE, ZERO = F(1), F(0)

def require(name, ok):
    assert ok, name
    print("PASS", name)

def ceilq(a,b):
    assert a>=0 and b>0
    return (a+b-1)//b

def ceilF(v):
    assert v>=0
    return ceilq(v.numerator,v.denominator)

# Elementary rational parameter bounds
elo, ehi = F(2718,1000), F(11,4)
require("e_lower",sum(
    (F(1,factorial(k)) for k in range(8)),ZERO)>elo)
require("e_upper",F(8,3)+F(5,96)<ehi)
require("sqrt2_lower",F(707,500)**2<2)
require("u_lower",8*F(707,500)>=11+F(39,125))
require("u_upper",F(43,16)**3<F(9,2)**2)

atan5=sum(
    ((-1)**k*F(1,(2*k+1)*5**(2*k+1))
     for k in range(6)), ZERO)
require("pi_lower",16*atan5-F(4,239)>F(157,50))

xlo=F(157,50)*elo**11*sum(
    (F(39,125)**k/factorial(k) for k in range(4)),ZERO)
require('amax_input',9*F(551,256)**3>F(37,4)**2)
require('t_left_exponent',16*F(551,256)**3>(12+F(6307,10000))**2)
require('sqrt_x_min',980**2<=XMIN)
pi_lo=16*sum((F((-1)**j,(2*j+1)*5**(2*j+1)) for j in range(12)),ZERO)-4*sum((F((-1)**j,(2*j+1)*239**(2*j+1)) for j in range(11)),ZERO)
require('x_min',F(157,50)*elo**12*sum((F(73,100)**j/factorial(j) for j in range(7)),ZERO)>XMIN)
require("x_max",4*ehi**18<XMAX)

eta=F(YM,1)/(6*F(11,4)*XMIN)
rmax=1+eta/2
xratio=1/(1-F(YM)*rmax/XMIN)
amin=F(1,55)
wmax=F(3,2*XMIN)

require("rmax",rmax<F(1001,1000))
require("amin",54*(1+eta)**2<55)
require("xratio",xratio<F(101,100))

# X^(k)=X p^k B_k(a), integer polynomial B_k
def xstep(v,k):
    z=[0]*(len(v)+2)
    for i,c in enumerate(v):
        z[i]+=c
        z[i+1]+=k*c
        if i:z[i+1]-=3*i*c
    while z and not z[-1]:z.pop()
    return z

def polyabs(v):
    d=len(v)-1
    return F(
        sum(abs(c)*37**(d-i) for i,c in enumerate(v)),
        37**d
    )

B=[[1]]
for k in range(1,M+1):
    B.append(xstep(B[-1],k))

require("B3",B[2]==[1,3,-1])
require("B6",B[5]==[1,15,25,0,-35,105])

# S_k=N_k/(1-w)^(k+1), with 4*N_k integer.
num={(0,0):9,(0,1):-5}
amp=[]

for k in range(M+1):
    aa=max(a for a,w in num)
    ww=max(w for a,w in num)
    v=sum(
        abs(c)*37**(aa-a)*3**w*500000**(ww-w)
        for (a,w),c in num.items()
    )
    amp.append(F(
        v*500000**(k+1),
        4*37**aa*500000**ww*499997**(k+1)
    ))

    nxt={}
    def add(a,w,v):
        nxt[(a,w)]=nxt.get((a,w),0)+v

    for (a,w),v in num.items():
        z=(k+1-3*a)*v
        add(a+1,w,z)
        add(a+1,w+1,-z)
        add(a,w+1,-(k+1)*v)
        if w:
            add(a,w,-w*v)
            add(a,w+1,w*v)

    num={key:v for key,v in nxt.items() if v}

C={}
for k in range(2,M+1):
    C[k]=(
        xratio*rmax**k*polyabs(B[k-1])
        +rmax**k*amp[k-1]/XMIN
    )

C2=F(26,25)
C3,C4=C[3],C[4]
Cfirst=F(113,50)
nu0=F(509,500)
Wmax=F(1000011,1000000)
A0min=F(969,1000)

require("amax_sharp_k2",24*F(707,500)>F(339,10))
require("C2",xratio*rmax**2*(1+F(10,339)+amp[1]/XMIN)<C2)
require("S1",amp[1]<1)
require("density_at_cutoff",F(120**120,factorial(119)*YM)<elo**120)
require("nu_lower",
    (1-F(3,XMIN))*(1+amin)>nu0)
require("first_slope",
    F(9,4)+wmax/(1-wmax)<Cfirst)
require("mu_lt_1",
    (Cfirst+120*C2)/500<1)
require("Wmax",
    1/(1-Cfirst**2/(2*nu0*XMIN))<Wmax)

# Gamma far tail and boundary derivatives
T=(1/elo)**(YM-120)*F(YM,120)**120
require("Gamma_tail",T<F(1,10**1200))
require("weighted_tail",
    1/(1-Cfirst*YM/XMIN)<2)
afar=F(11,10)
require("density_derivatives",
    1+F(119,YM)<afar)

Lfar=(
    2*sum((afar**q for q in range(M)),ZERO)
    +2*afar**M
)
require("far_IBP",Lfar<10**11)

# Bell derivative bounds, all rounded upward
BSCALE=10**950
L=[0,ceilF(BSCALE*(Cfirst+C2*YM)/XMIN)]
L.extend(
    ceilF(BSCALE*C[k]/XMIN**(k-1))
    for k in range(2,M+1)
)

bell=[BSCALE]
for n in range(1,M):
    z=sum(
        comb(n-1,j-1)*bell[n-j]*L[j]
        for j in range(1,n+1)
    )
    bell.append(ceilq(z,BSCALE))

require("Bell_at_cutoff",
    all(Wmax*v<2*BSCALE for v in bell))

# All n>=2 theta terms, no finite truncation
require("theta_tail",
    2**(M+6)*10**1500<2**XMIN)

def rising(k):
    z=1
    for i in range(k):
        z*=120+i
    return z

require("A0_positive",
    1-C2*rising(2)/F(2*XMIN)-T>A0min)

# Centered moments of Gamma(120,1)
@lru_cache(None)
def moment(n):
    if n==0:return 1
    return 120*sum(
        comb(n-1,k-1)*factorial(k-1)*moment(n-k)
        for k in range(2,n+1)
    )

@lru_cache(None)
def abscent(n):
    if n%2==0:return moment(n)
    v=moment(n-1)*moment(n+1)
    r=isqrt(v)
    return r if r*r==v else r+1

m2,m3,m4=moment(2),abscent(3),moment(4)
require("central_moments",
    (m2,m3,m4)==(120,2296,43920))

# Signed, correlated bounds on b2 and b4
EWZ=(
    Wmax*((Cfirst+120*C2)*m2+C2*m3)/XMIN
    +Wmax*(YM+120)*T
)

b2sharp=(
    Wmax*C2**2*m2/XMIN
    +C3*EWZ/XMIN
    +Wmax*C4*m2/(2*XMIN**2)
)/(2*A0min)

U3=(
    C2*C3*EWZ/XMIN
    +Wmax*(C3**2/F(2)+C2*C4)*m2/XMIN**2
)

b4sharp=(
    Wmax*(C2**4*m4+6*C2**2*C3*m3
          +3*C3**2*m2)/XMIN**2
    +4*U3+Wmax*C4/XMIN
)/(24*A0min)

# Positive generating-series majorant.
# Fixed-point directed arithmetic, common scale.
SCALE=10**1050
PREC=10**30
G=[{} for _ in range(M+1)]
G[1]={1:ceilF(SCALE*C2/F(980))}
G[2]={1:ceilF(SCALE*C3/F(2*XMIN))}
for k in range(3,M+1):
    G[k]={0:ceilF(
        SCALE*C[k]/F(factorial(k)*980**(k-2))
    )}

P=[{0:SCALE}]
for n in range(1,M+1):
    acc={}
    for k in range(1,n+1):
        for d1,c1 in G[k].items():
            for d0,c0 in P[n-k].items():
                d=d0+d1
                acc[d]=acc.get(d,0)+k*c1*c0
    P.append({
        d:ceilq(v,n*SCALE)
        for d,v in acc.items()
    })

b=[0]*(M+1)
ratio=Wmax/A0min
for n in range(1,M+1):
    raw=sum(v*abscent(d) for d,v in P[n].items())
    b[n]=ceilF(ratio*raw)

old2,old4=b[2],b[4]
b[2]=min(b[2],ceilF(SCALE*b2sharp))
b[4]=min(b[4],ceilF(SCALE*b4sharp))
C5,C6=C[5],C[6]
am=abscent
EWZ3=Wmax*(240+((Cfirst+120*C2)*am(4)+C2*am(5))/XMIN)+Wmax*10**15*T
require("tail cubic factor", (YM+120)**3+6*(YM+120)**2+24*(YM+120)+48<10**15)
UT3=(
    C2**3*C3*EWZ3/XMIN**2
    +Wmax*(F(3,2)*C2**2*C3**2
            +C2**3*C4)*am(4)/XMIN**3
)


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
    (1+3*F(1,37)+amp[2]/XMIN)
    *rc**3/(1-F(120)*rc/XMIN)
)
G3=F(1082,1000)

require("centered_T3_bound",G3bound<G3)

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
require("T3_square_improves_b6",b6<b6_old)

b[6]=min(b[6],ceilF(SCALE*b6))


require("b2_improved",F(b[2],SCALE)<F(27,100000))
require("b4_improved",F(b[4],SCALE)<F(31,10**8))

# Only equal-parity entries: k=i+j-2r is even.
# Therefore nu^(-k/2) <= (500/509)^(k/2)
# with no square-root rounding.

@lru_cache(None)
def rootup(i,j):
    q=factorial(i)*factorial(j)
    r=isqrt(q)
    return r if r*r==q else r+1

U=[[0]*N for _ in range(N)]
for i in range(N):
    for j in range(i,N):
        if (i-j)%2:continue
        z=0
        root=rootup(i,j)
        for r in range(min(i,j)+1):
            k=i+j-2*r
            if k==0:continue
            v=k//2
            numerator=(
                PREC*root*comb(k,i-r)*b[k]*500**v
            )
            denominator=(
                SCALE*factorial(r)*509**v
            )
            z+=ceilq(numerator,denominator)
        U[i][j]=U[j][i]=z

# Complete tails AFTER both congruences
coeffbound=10**105
require("Hermite_coeff_bound",all(
    F(factorial(i))*ehi**35/F(5**i)<coeffbound
    for i in range(N)
))

tail_scale=(
    F(2*N*coeffbound**2*XMAX**(N-1),1)
    /A0min
)
EGamma=tail_scale*Lfar*T
ETheta=tail_scale*F(1,10**1500)

require("Gamma_after_congruence",
    EGamma<F(1,10**11))
require("Theta_after_congruence",
    ETheta<F(1,10**410))

# Integer power iteration ONLY proposes positive weights.
# Final Schur ratios are exact rational certificates.
def schur(indices):
    weights=[1]*len(indices)
    W=10**42

    for _ in range(200):
        values=[
            sum(
                U[i][j]*weights[jj]
                for jj,j in enumerate(indices)
            )
            for i in indices
        ]
        maximum=max(values)
        new=[
            max(1,ceilq(v*W,maximum))
            for v in values
        ]
        if new==weights:break
        weights=new

    bound=max(
        F(
            sum(
                U[i][j]*weights[jj]
                for jj,j in enumerate(indices)
            ),
            PREC*weights[ii]
        )
        for ii,i in enumerate(indices)
    )
    return bound


# Cauchy on |y|=1. The theta tail bound absorbs both IBP
# integral and all nonzero end terms, including p>=120.
require("theta_all_endpoints",
    (2**M+M*factorial(M)**2)*2**6*10**1500<2**XMIN)

for n in (95,100):
    ev=schur(list(range(0,n,2)))
    od=schur(list(range(1,n,2)))
    print("N",n,"EVEN",float(ev),"ODD",float(od),
          "PASS",max(ev,od)+EGamma+ETheta<1)
