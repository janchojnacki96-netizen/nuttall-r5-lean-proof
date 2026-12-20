#!/usr/bin/env python3
"""S03/R: nonlinear chi + parity projection.

Full theta, alpha=3/2, m=120.
Uniform t in [7/4, 15/8], all 1 <= j <= 100.
Pure Python; exact rational comparisons.
"""
from fractions import Fraction as Q
from math import factorial

Z = Q(0)

def e_lo(x, n=42):
    return sum(
        (x**k / factorial(k) for k in range(n)), Z
    )

def e_hi(x, n=42):
    assert 0 <= x < n+1
    return e_lo(x,n) + (
        x**n / factorial(n) / (1-x/Q(n+1))
    )

def cosh_hi(x, n=32):
    return sum(
        (x**(2*k)/factorial(2*k)
         for k in range(n)),Z
    ) + (
        x**(2*n)/factorial(2*n)
        / (1-x*x/Q((2*n+1)*(2*n+2)))
    )

def check(name, condition):
    assert condition, name
    print("PASS",name)

# Elementary exact bounds: pi, t^(3/2), exp.
pi_lo = (
    16*sum(
        ((-1)**k*Q(1,(2*k+1)*5**(2*k+1))
         for k in range(12)),Z
    )
    -4*sum(
        ((-1)**k*Q(1,(2*k+1)*239**(2*k+1))
         for k in range(11)),Z
    )
)

check("pi_lower",pi_lo>Q(314159,100000))
check("t_min_power",Q(7,4)**3>Q(463,200)**2)
check("outer_sqrt_bound",
      Q(7,5)**2>Q(15,8)+Q(1,12))
check("outer_x",
      pi_lo*e_lo(Q(214,25))>16000)
check("real_x",
      pi_lo*e_lo(Q(463,50))>33000)
check("inner_sqrt",
      Q(139,100)**2>Q(15,8)+Q(11,250))

inner_u=(
    Q(463,200)
    -Q(3,2)*Q(139,100)*Q(11,250)
)
check("inner_x",pi_lo*e_lo(4*inner_u)>22500)

# Analytic eta representation and complete theta tail.
eta_error=Q(64,16000)*(
    120+Q(29040,16000)
    +Q(1771440,16000**2)
)

check("A1_error",eta_error<Q(488,1000))
check("theta_tail",
      3*Q(2,5)**12<Q(1,1000))
check("full_A_error",
      eta_error+Q(1,1000)<Q(49,100))
check("complex_sector",
      Q(7,10)+Q(7,40)/Q(107,50)<Q(3,2))
check("Re_x",
      16000*(1-Q(7,10)**2/2)>12000)
check("log_A",
      e_lo(Q(7,10),10)>Q(100,51))

# Uniform derivative estimates on inner complex disk.
Tmin=Q(7,4)-Q(11,250)
Tmax=Q(15,8)+Q(11,250)

qmin=Q(7836,1000)
qmax=Q(8312,1000)
qpmax=Q(2297,1000)
qppmax=Q(674,1000)

check("qmin",qmin*qmin<36*Tmin)
check("qmax",qmax*qmax>36*Tmax)
check("qpmax",qpmax*qpmax*Tmin>9)
check("qppmax",
      qppmax*qppmax*Tmin**3>Q(9,4))

gap=Q(1,12)-Q(11,250)
D1=Q(7,10)/gap
D2=2*Q(7,10)/gap**2
D3=6*Q(7,10)/gap**3

# Derivatives of log(1-3/(2x)), all below 1.
p=Q(3,2*22500)
lograt1=p*qmax/(1-p)
lograt2=(
    p*(qmax*qmax+qpmax)/(1-p)
    +p*p*qmax*qmax/(1-p)**2
)
lograt3=(
    p*(qmax**3+3*qmax*qpmax+qppmax)/(1-p)
    +3*p*p*qmax*(qmax*qmax+qpmax)/(1-p)**2
    +2*p**3*qmax**3/(1-p)**3
)
check("log_amplitude_derivatives",
      max(lograt1,lograt2,lograt3)<1)

E1=471*qmax/4+60/Tmin+1+D1
E2=471*qpmax/4+60/Tmin**2+1+D2
E3=471*qppmax/4+120/Tmin**3+1+D3

check("L_minus_x_derivatives",
      E1<1040 and E2<1200 and E3<69200)

# H'=(log(L''/L'))' and G=(log L')''.
a0=22500*qmin
c0=22500*(qmin*qmin-qpmax)

ra=qmax+qpmax/qmin
rc=qmax+(
    (2*qmax*qpmax+qppmax)
    /(qmin*qmin-qpmax)
)
rd=qmax*qmax+3*qpmax+qppmax/qmin

dca=(Q(1200)+ra*1040)/(a0-1040)
ddc=(Q(69200)+rc*1200)/(c0-1200)
dda=(Q(69200)+rd*1040)/(a0-1040)

H0=Q(1,2*Tmin)*(
    1+3/(12*Tmin*qmin/6-1)
)
G0=qpmax+qppmax/qmin+(qpmax/qmin)**2

H=H0+ddc+dca
G=G0+dda+dca*(2*ra+dca)

check("H_prime",H<Q(9,20))
check("G_second",G<5)

# Nonlinear inverse via Rouche.
h=Q(11,500)

check("real_q_lower",
      Q(793,100)**2<63)
check("real_qp_lower",
      Q(219,100)**2*Q(15,8)<9)
check("sqrt_Lpp",
      33000*(63+Q(219,100))-1200>1460**2)
check("Lprime_over_x",
      Q(793,100)-Q(1040,33000)>Q(789,100))
check("root_sqrt",
      Q(689,500)**2>Q(15,8)+h)
check("root_x_ratio",
      e_hi(6*Q(689,500)*h)<Q(6,5))
check("root_Lpp_bound",
      Q(6,5)*(36*(Q(15,8)+h)+qpmax)
      +Q(1200,33000)<85)

rouche=(
    Q(28)/(h*1460)
    +85*h/(2*Q(789,100))
)
check("chi_holomorphic",rouche<1)

# Exact nonlinear kernel and parity projection.
phi=Q(9,20)*(2*h)+5*h*h
ub=Q(23,1000)
check("U_bound",e_hi(phi)-1<ub)

# Cauchy coefficient sums, with a=10, radius=28.
r=Q(5,14)
even=Z
odd=Z

for k in range(81):
    sk=sum(
        (Q(1,(m+1)*(k-m+1))
         for m in range(k+1)),Z
    )
    if k>=1 and k%2:
        odd+=sk*r**k
    elif k>=2:
        even+=sk*r**k

# Remaining series: s_k<=1.
tail=r**81/(1-r)

Re=100*ub*(even+tail)
Ro=100*ub*(odd+tail)

cost=e_hi(Re)*cosh_hi(Ro)-1
check("all_same_parity_blocks",cost<Q(97,100))

print("H_PRIME_BOUND",format(float(H),".12g"))
print("G_SECOND_BOUND",format(float(G),".12g"))
print("EVEN_R_BOUND",format(float(Re),".12g"))
print("ODD_R_BOUND",format(float(Ro),".12g"))
print("BLOCK_ERROR_BOUND",format(float(cost),".12g"))
print("ALL_RANKS_1_TO_100_ON_[7/4,15/8]")
