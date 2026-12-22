#!/usr/bin/env python3
"""S03/R: Hermite/Laguerre, full theta, alpha=3/2, m=120.

Uniform rational-majorant test for 2 <= t <= 43/16,
all leading Hankel minors weighted and parity tests.

No external data or packages. Analytic inequalities
are justified separately; this script verifies their
finite rational consequences.
"""
from fractions import Fraction as F
from math import comb, factorial, isqrt
from functools import lru_cache

N = 60
M = 2 * (N - 1)
YM = 2000
XMIN = 250000
XMAX = 400000000
ONE, ZERO = F(1), F(0)

def require(name, condition):
    if not condition:
        raise AssertionError(name)
    print("PASS", name)

# 1. Rational global parameters

e_lower = F(2718, 1000)
e_upper = F(11, 4)

require(
    "e_lower",
    sum((F(1, factorial(k))
         for k in range(8)), ZERO) > e_lower
)
# e < 8/3 + 5/96 < 11/4;
# factorial ratios in the tail are <= 1/5.
require(
    "e_upper",
    F(8, 3) + F(5, 96) < e_upper
)

# Machin identity:
# pi = 16 atan(1/5) - 4 atan(1/239).
# Six alternating terms give a lower bound
# for atan(1/5); atan(1/239) < 1/239.
atan5_lower = sum(
    ((-1)**k * F(1, (2*k + 1) * 5**(2*k + 1))
     for k in range(6)),
    ZERO
)
require(
    "pi_lower",
    16 * atan5_lower - F(4, 239) > F(157, 50)
)

require("sqrt2_lower", F(707, 500)**2 < 2)
require(
    "u_min",
    8 * F(707, 500) >= 11 + F(39, 125)
)
require(
    "u_max",
    F(43, 16)**3 < F(9, 2)**2
)

x_lower = (
    F(157, 50) * e_lower**11 *
    sum(
        (F(39, 125)**k / factorial(k)
         for k in range(4)),
        ZERO
    )
)
x_upper = 4 * e_upper**18

require("x_min", x_lower > XMIN)
require("x_max", x_upper < XMAX)

# 2. Uniform variables on 0 <= y <= YM

eta = F(YM, 1) / (6 * F(11, 4) * XMIN)
rmax = 1 + eta / 2
Xi = 1 / (1 - F(YM) * rmax / XMIN)

amax = F(1, 33)
amin = F(1, 55)
wmax = F(3, 2 * XMIN)

require("rmax", rmax < F(1001, 1000))
require("amin", 54 * (1 + eta)**2 < 55)
require("Xi", Xi < F(101, 100))

# 3. X derivatives:
# B_1=1,
# B_(k+1)=(1+k*a)*B_k-3*a^2*B_k'

def X_step(poly, k):
    out = [ZERO] * (len(poly) + 2)
    for i, c in enumerate(poly):
        out[i] += c
        out[i+1] += k*c
        if i:
            out[i+1] -= 3*i*c

    while out and not out[-1]:
        out.pop()
    return out

def poly_bound(poly, a):
    return sum(
        (abs(c)*a**i for i, c in enumerate(poly)),
        ZERO
    )

B = [[ONE]]
for k in range(1, M+1):
    B.append(X_step(B[-1], k))

require("B2", B[1] == [1, 1])
require("B3", B[2] == [1, 3, -1])
require("B4", B[3] == [1, 6, -1, 3])
require("B5", B[4] == [1, 10, 5, 5, -15])
require("B6", B[5] == [1, 15, 25, 0, -35, 105])

# 4. Rational numerator N_r(a,w):
# S_r=N_r/(1-w)^(r+1)
# N_0 = 9/4 - 5w/4
#
# U_r=(r+1)a N_r -3a^2 d_a N_r
# N_(r+1)=(1-w)U_r
#          -w(1-w)d_w N_r-(r+1)w N_r
#
# Sparse polynomial representation:
# {(degree_a,degree_w): Fraction}

def add(*polys):
    out = {}
    for poly in polys:
        for key, v in poly.items():
            out[key] = out.get(key, ZERO) + v
    return {k:v for k,v in out.items() if v}

def scale(poly, c):
    return {k:v*c for k,v in poly.items() if v*c}

def shift(poly, da, dw):
    return {
        (a+da, w+dw):v
        for (a,w),v in poly.items()
    }

def deriv_a(poly):
    return {
        (a-1,w):v*a
        for (a,w),v in poly.items() if a
    }

def deriv_w(poly):
    return {
        (a,w-1):v*w
        for (a,w),v in poly.items() if w
    }

num = {(0,0):F(9,4), (0,1):-F(5,4)}
amp = []

for r in range(M+1):
    bound = sum(
        (abs(v)*amax**a*wmax**w
         for (a,w),v in num.items()),
        ZERO
    )
    amp.append(bound/(1-wmax)**(r+1))

    U = add(
        scale(shift(num,1,0),r+1),
        scale(shift(deriv_a(num),2,0),-3)
    )
    V = add(
        deriv_w(num),
        scale(shift(deriv_w(num),0,1),-1),
        scale(num,r+1)
    )
    num = add(
        U,
        scale(shift(U,0,1),-1),
        scale(shift(V,0,1),-1)
    )

# 5. Exact rational bounds C_k

C = {}
for k in range(2,M+1):
    C[k] = (
        Xi*rmax**k*poly_bound(B[k-1],amax)
        + rmax**k*amp[k-1]/XMIN
    )

C2 = F(26,25)
nu_lower = F(509,500)
Cfirst = F(113,50)

require("C2_lt_1.04", C[2] < C2)
require(
    "nu_gt_1.018",
    (1-F(3,XMIN))*(1+amin) > nu_lower
)
require("S1_lt_1", amp[1] < 1)
require("nu_lt_2", C2 < 2)
require(
    "ellprime_at_zero",
    F(9,4)+wmax/(1-wmax)<Cfirst
)
require(
    "mu_abs_lt_1",
    (Cfirst+C2*120)/500 < 1
)

Wmax = F(1000011,1000000)
require(
    "Wmax",
    1/(1-Cfirst**2/(2*nu_lower*XMIN))<Wmax
)

# 6. Far Gamma tail

T = (
    (1/e_lower)**(YM-120)
    * F(YM,120)**120
)
require("Gamma_tail", T < F(1,10**660))

require(
    "weighted_Gamma_tail",
    1/(1-Cfirst*YM/XMIN) < 2
)

afar = F(11,10)
require(
    "Gamma_density_derivative",
    1+F(119,YM)<afar
)

# Increasing bound in p: the p=62 check
# controls every preceding p.
for p in (0,1,2,6,32,M):
    cost = (
        2*sum((afar**q for q in range(p)),ZERO)
        +2*afar**p
    )
    require(
        f"IBP_far_p_{p}",
        cost<10000000
    )

# 7. Bell bounds on W_1 derivatives at YM

logabs = [
    ZERO,
    (Cfirst+C2*YM)/XMIN
]
logabs.extend(
    C[k]/XMIN**(k-1)
    for k in range(2,M+1)
)

bell = [ONE]
for n in range(1,M):
    bell.append(
        sum(
            (
                F(comb(n-1,j-1))
                *bell[n-j]*logabs[j]
                for j in range(1,n+1)
            ),
            ZERO
        )
    )

require(
    "boundary_derivatives_lt_2",
    all(Wmax*v<2 for v in bell)
)

# 8. Infinite theta tail n>=2

# From monotonicity and integration by parts:
# |E sum_n W_n^(p)| <= 2^p 64 exp(-3x).
# Since exp(-3x)<2^(-x), it suffices to
# compare powers of integers exactly.

require(
    "full_theta_tail_lt_1e-1500",
    2**(M+6)*10**1500 < 2**XMIN
)

# 9. Normalization F(0)=A0

def rising(k):
    z=1
    for i in range(k):
        z*=120+i
    return z

A0min=F(969,1000)
require(
    "F0_gt_0.969",
    ONE-C2*rising(2)/F(2*XMIN)-T>A0min
)

# 10. Majorant gamma_k(Z)
#
# gamma_1=C2*Z/500
# gamma_2=C3*Z/(2*250000)
# gamma_k=Ck/(k!*500^(k-2)), k>=3

gamma=[{} for _ in range(M+1)]
gamma[1]={1:C2/F(500)}
gamma[2]={1:C[3]/F(2*XMIN)}

for k in range(3,M+1):
    gamma[k]={
        0:C[k]/F(factorial(k)*500**(k-2))
    }

# 11. Polynomial coefficients:
# p_0=1
# n*p_n=sum(k*gamma_k*p_(n-k))

P=[{0:ONE}]

for n in range(1,M+1):
    acc={}
    for k in range(1,n+1):
        for deg0,c0 in P[n-k].items():
            for deg1,c1 in gamma[k].items():
                deg=deg0+deg1
                acc[deg]=acc.get(deg,ZERO)+k*c0*c1
    P.append({deg:v/n for deg,v in acc.items()})

# 12. Exact centered Gamma moments

@lru_cache(maxsize=None)
def centered(n):
    if n==0:
        return 1
    return sum(
        (
            comb(n,k)*(-120)**(n-k)*rising(k)
            for k in range(n+1)
        )
    )

@lru_cache(maxsize=None)
def centered_abs_majorant(n):
    if n%2==0:
        return centered(n)

    v=centered(n-1)*centered(n+1)
    root=isqrt(v)
    return root if root*root==v else root+1

# 13. Coefficient bounds |[z^k]F|/F(0)

Wratio=Wmax/A0min
b=[ZERO]*(M+1)

for k in range(1,M+1):
    b[k]=Wratio*sum(
        (
            v*centered_abs_majorant(deg)
            for deg,v in P[k].items()
        ),
        ZERO
    )

Z2=centered_abs_majorant(2)
Z3=centered_abs_majorant(3)
b1 = (F(C2,500)*(Wmax*((Cfirst+120*C2)*Z2+C2*Z3)/XMIN
      +4*YM*T) + C[3]*Wmax*Z2/(2*XMIN*500))/A0min
b[1]=min(b[1],b1)
require("centered_b1",b1<F(152,10**6))
eta_root=F(99112,100000)
require("eta_root",eta_root**2>1/nu_lower)

# 14. Matrix norm after Hermite congruence

@lru_cache(maxsize=None)
def sqrt_upper(n):
    r=isqrt(n)
    return r if r*r==n else r+1

@lru_cache(maxsize=None)
def entry(i,j):
    factor=sqrt_upper(factorial(i)*factorial(j))
    return sum(
        (
            F(
                factor*comb(i+j-2*r,i-r),
                factorial(r)
            )*b[i+j-2*r]*(1/nu_lower)**((i+j-2*r)//2)*(eta_root if (i+j-2*r)%2 else ONE)
            for r in range(min(i,j)+1)
            if i+j-2*r>=1
        ),
        ZERO
    )

def row_norm_bound(n):
    return max(
        sum((entry(i,j) for j in range(n)),ZERO)
        for i in range(n)
    )

# 15. Both tails AFTER congruence

coeffbound=10**62

require(
    "Hermite_coefficient_bound",
    all(
        F(factorial(i))*e_upper**35/F(5**i)
        <coeffbound
        for i in range(N)
    )
)

tailmatrix=(
    F(
        2*N*coeffbound**2*XMAX**(N-1),
        1
    )
    *(10000000*T+F(1,10**1500))/A0min
)

require(
    "tail_after_congruence_lt_1e-18",
    tailmatrix<F(1,10**18)
)


# 16. Weighted bounds for the two restrictions of the form
Q=10**26
U=[[int((Q*v.numerator+v.denominator-1)//v.denominator)+1
     for v in (entry(i,j) for j in range(N))] for i in range(N)]
require("tails at each entry",tailmatrix < F(1,Q))

def weighted(ids):
    w=[Q]*len(ids)
    for _ in range(220):
        s=[sum(U[i][j]*v for j,v in zip(ids,w)) for i in ids]
        top=max(s)
        v=[max(1,(z*Q+top//2)//top) for z in s]
        if v==w: break
        w=v
    lo=min(F(sum((U[i][j]-2)*v for j,v in zip(ids,w)),Q*wi)
           for i,wi in zip(ids,w))
    up=max(F(sum(U[i][j]*v for j,v in zip(ids,w)),Q*wi)
           for i,wi in zip(ids,w))
    return lo,up

for n in (40,53,54,55,56,57,58,59,60):
    lo,up=weighted(range(n))
    il,iu=weighted(range(0,n,2))
    jl,ju=weighted(range(1,n,2))
    print(n,"full",float(up),"even",float(iu),"odd",float(ju),
          "parity test",max(iu,ju)<1,"first barrier",float(max(il,jl)))
