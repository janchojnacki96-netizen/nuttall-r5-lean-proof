#!/usr/bin/env python3
# S03/R: nonlinear L'-normalized congruence.
# Full theta, alpha=3/2, m=120.
# Uniform 13/8 <= t <= 7/4, all j <= 100.

from fractions import Fraction as Q
from math import factorial

Z = Q(0)

def check(name, test):
    if not test:
        raise AssertionError(name)
    print("PASS", name)

def exp_lo(v, n=65):
    return sum(
        (v**k / factorial(k) for k in range(n)), Z
    )

def exp_hi(v, n=65):
    assert 0 <= v < n+1
    return exp_lo(v, n) + (
        v**n / factorial(n)
        / (1 - v/Q(n+1))
    )

check("e_lower",
    sum((Q(1, factorial(k)) for k in range(8)), Z)
    > Q(2718, 1000))

# 1. Uniform complex geometry.
# Re(a+ib)^(3/2) >= a^(3/2)-3b^2/(8 sqrt(a)).

ao, ai = Q(301,200), Q(309,200)
so, si = Q(613,500), Q(31,25)

check("sqrt_lower", so**2 < ao and si**2 < ai)

uout = ao*so - Q(3,8)*(Q(3,25)**2)/so
uin = ai*si - Q(3,8)*(Q(2,25)**2)/si

check("Re_power_bounds",
    uout > Q(46,25) and uin > Q(191,100))

# Machin formula for pi.
atan5 = sum((
    (-1)**k*Q(1,(2*k+1)*5**(2*k+1))
    for k in range(10)
), Z)

atan239 = sum((
    (-1)**k*Q(1,(2*k+1)*239**(2*k+1))
    for k in range(9)
), Z)

pi_lo = 16*atan5 - 4*atan239

check("pi_lower", pi_lo > Q(314159,100000))
check("x_outer_gt_4900",
      pi_lo*exp_lo(4*uout) > 4900)
check("x_inner_gt_6200",
      pi_lo*exp_lo(4*uin) > 6200)
check("x_real_gt_12400",
      pi_lo*exp_lo(Q(8284,1000)) > 12400)

check("angular_wedge",
    Q(137,100)**2 > Q(187,100)
    and Q(3,2)*Q(137,100)*Q(3,25) < Q(1,4))

check("cos1_lower",
    1-Q(1,2)+Q(1,24)-Q(1,720) > Q(27,50))

check("imag_kappa",
    Q(1,4)/(24*Q(46,25)**2) < Q(1,300))

check("sector_damping",
    Q(1,2)*Q(27,50)-Q(1,300) > Q(13,50))

# 2. First-weight analytic logarithm.
# P(w) = [log(1+w)/w] * J(a),
# J(a) = integral_0^1 (1+s*a)^(-1/3) ds.
#
# For Re w >= 0 and |w| <= 1/4:
# |(log P)''| < 6/5,
# |C'(w)| < 21/10.

Rsecond = (
    Q(2,3)/Q(7,8)
    +(Q(1,2)/Q(7,8))**2
)

Jsecond = (
    (
        Q(1,6)*Q(7,50)**2
        +Q(9,50)*Q(7,50)
    )/Q(99,100)
    +(Q(9,50)*Q(7,50)/Q(99,100))**2
)

check("log_P_second",
      Rsecond+Jsecond < Q(6,5))

Cprime = (
    Q(1,20)*Q(11,10)*Q(13,10)
    +Q(51,50)*Q(1,3)*Q(13,10)
    +Q(51,50)*Q(11,10)*Q(101,100)
)

check("Cprime", Cprime < Q(21,10))

check("P_decay",
      Q(13,50)-Q(3,5)*Q(1,4) >= Q(11,100))

# 3. Resummation A_ref.
# A_ref = (1 + 119*kappa/x)^(-120).
# B = A/A_ref.

xmin = 4900
kmax = Q(53,100)
gamma = Q(11,100)

alpha = 119*gamma
beta = 119*kmax

relative = (
    (1+beta/Q(xmin))**120
    * (
        Q(21,10)*Q(120,xmin)
        *(1+alpha/Q(xmin))**(-121)
        +119*Q(3,5)*Q(120*121,xmin*xmin)
        *(1+alpha/Q(xmin))**(-122)
    )
)

# Tail eta > 1225, with exponential Markov bound.
tail = (
    Q(1000,2718)**612
    *(
        2*2**120
        +Q(2*120*2**121,xmin)
        +Q(120*121*2**122,xmin*xmin)
    )
)

check("Gamma_far_tail",
      tail < Q(1,10**200))

# The complete infinite theta sum n >= 2.
check("full_theta_tail",
      4*10**200 < 2**(3*2646))

check("relative_A_error",
      relative
      +(tail+Q(1,10**200))*(1+beta/Q(xmin))**120
      < Q(8,25))

check("log_B",
      exp_lo(Q(2,5),10) > Q(25,17))

print("RELATIVE_A_MAIN",
      format(float(relative),".15g"))

# 4. Explicit derivatives of
# 120*log(1 + 119*kappa/x).
#
# kappa = 1/2 + 1/(24*T^(3/2)).
# x'/x = 6*sqrt(T).

kmin = Q(47,100)
kd = [Z,Q(3,100),Q(1,20),Q(1,10),Q(3,10)]

qmax = Q(41,5)
qp = Q(5,2)
qpp = Q(4,5)
qppp = Q(4,5)

J1 = qmax + kd[1]/kmin
J2 = qp + kd[2]/kmin + (kd[1]/kmin)**2
J3 = (
    qpp + kd[3]/kmin
    +3*kd[2]*kd[1]/kmin**2
    +2*(kd[1]/kmin)**3
)
J4 = (
    qppp + kd[4]/kmin
    +(4*kd[3]*kd[1]+3*kd[2]**2)/kmin**2
    +12*kd[2]*kd[1]**2/kmin**3
    +6*kd[1]**4/kmin**4
)

check("log_kappa_jets",
    J1 < Q(83,10) and J2 < Q(27,10)
    and J3 < Q(11,10) and J4 < Q(8,5))

tlo, sr = Q(309,200), Q(31,25)

check("q_bounds",
    Q(37,5)**2 < 36*tlo
    and qmax**2 > 36*Q(183,100)
    and 3/sr < qp
    and Q(3,2)/(tlo*sr) < qpp
    and Q(9,4)/(tlo*tlo*sr) < qppp)

check("kappa_bounds",
    Q(1,2)-1/(24*tlo*sr) > kmin
    and Q(1,2)+1/(24*tlo*sr) < kmax
    and 1/(16*tlo*tlo*sr) < kd[1]
    and Q(5,32)/(tlo**3*sr) < kd[2]
    and Q(35,64)/(tlo**4*sr) < kd[3]
    and Q(315,128)/(tlo**5*sr) < kd[4])

j1,j2,j3,j4 = (
    Q(83,10),Q(27,10),Q(11,10),Q(8,5)
)

dmax = Q(1,98)
d1 = dmax*j1
d2 = dmax*(j1*j1+j2)
d3 = dmax*(j1**3+3*j1*j2+j3)
d4 = dmax*(
    j1**4 +6*j1*j1*j2 +3*j2*j2
    +4*j1*j3+j4
)

den = 1-dmax

ref2 = 120*(d2/den + d1*d1/den**2)
ref3 = 120*(
    d3/den+3*d1*d2/den**2+2*d1**3/den**3
)
ref4 = 120*(
    d4/den
    +(4*d1*d3+3*d2**2)/den**2
    +12*d1*d1*d2/den**3
    +6*d1**4/den**4
)

check("ref_derivatives",
    ref2 < 150 and ref3 < 1000 and ref4 < 20000)

# 5. Derivatives of L-x on |T-t| <= 2/25.
#
# L-x = 471*T^(3/2) + 60*log(T)
#       -log(1-3/(2*x))
#       +120*log(1+119*kappa/x)
#       -log(B) + constant.
#
# The log(B) Cauchy gap is 1/25.

D2 = 300+26+1+150+500
D3 = 100+35+32+1000+37500
D4 = 100+70+3200+20000+3750000

check("D2_D3_D4",
    D2 < 1100
    and D3 < 42000
    and D4 < 3800000)

# Improved D3 on |T-t|<=1/25,
# with Cauchy gap 2/25.
check("D3_inverse_disk",
    100+35+4+1000+4688 < 6000)

# 6. Estimate G = sup |(log L'')''|.
# Write L'' = x''*(1+e).

Fmin = Q(37,5)**2-qp
Fp = 2*qmax*qp+qpp
Fpp = 2*qp*qp+2*qmax*qpp+qppp

r = qmax+Fp/Fmin
lg0 = qp+Fpp/Fmin+(Fp/Fmin)**2

check("x_second_log",
      r < 9 and lg0 < 4)

e = Q(1100,320000)
e1 = Q(42000+9*1100,320000)
e2 = Q(
    3800000+18*42000+(81+4)*1100,
    320000
)

G = lg0+e2/(1-e)+e1**2/(1-e)**2

check("log_Lpp_second", G < 19)
print("LOG_LPP_SECOND",
      format(float(G),".12g"))

# 7. Rouche for the inverse of L'.
#
# L'(t+xi) = L'(t)+sqrt(L''(t))*s.
# |xi| = h = 1/25, |s| <= 24.

h = Q(1,25)

check("x_ratio_inverse_disk",
      exp_hi(Q(81,10)*h) < Q(7,5))

rouche = (
    Q(24)/(850*h)
    +h/Q(2) * (
        (Q(7,5)*600+Q(6000,12400))
        /(Q(117,2)-Q(1100,12400))
    )
)

check("inverse_holomorphic", rouche < 1)
print("ROUCHE_RATIO",
      format(float(rouche),".12g"))

# 8. Exact nonlinear kernel.
#
# U(s,w) = c*L''(t+xi(s)+xi(w))
#          /[L''(t+xi(s))*L''(t+xi(w))] -1.
#
# U(s,0)=U(0,w)=0, so its double
# Taylor series starts at s*w.

v = exp_hi(Q(19,625))-1

check("U_sup",
      v < Q(31,1000))

# Cauchy radius 24, coefficient weight 10.
rcoef = Q(5,12)

S = (
    sum(
        (rcoef**k/Q(k+1) for k in range(1,81)),
        Z
    )
    +rcoef**81/(Q(82)*(1-rcoef))
)

Rbudget = 100*Q(31,1000)*S*S

check("log_kernel_remainder",
      Rbudget < Q(27,100))

check("operator_error",
      exp_hi(Q(27,100))-1 < Q(31,100))

print("LOG_KERNEL_NORM",
      format(float(Rbudget),".12g"))
print("MATRIX_ERROR_BOUND",
      format(float(exp_hi(Rbudget)-1),".12g"))
print("ALL_RANKS_1_TO_100_ON_[13/8,7/4]")

# Independent supplemental checks for real curvature and damping monotonicity.
check("real_power_ge_2071_over_1000", Q(13,8)**3 > Q(2071,1000)**2)
check("real_curvature_gt_850_squared", 12400*Q(117,2)-1100>850**2)
check("inner_second_gt_320000", 6200*Fmin > 320000)
check("reference_monotonicity", 120*beta-122*alpha-2*alpha*beta/xmin > 0)
check("ref_size_inner", 119*kmax/6200 < dmax)
check("x_prime_ratio_constants", Q(81,10)**2>36*(Q(7,4)+h))
check("x_third_ratio_constants", Q(81,10)**3+3*Q(81,10)*qp+qpp<600)
