#!/usr/bin/env python3
# S03/R: gamma-resummed fourth-jet audit
# Full theta, alpha=3/2, m=120
# Uniform 3/2 <= t <= 13/8
from fractions import Fraction as F
from math import factorial, comb, prod

Z, O = F(0), F(1)

def check(name, condition):
    assert condition, name
    print("PASS", name)

def elo(x, n=65):
    return sum((x**k/factorial(k) for k in range(n)), Z)

def ehi(x, n=65):
    assert 0 <= x < n+1
    return elo(x,n) + (
        x**n/factorial(n))/(1-x/F(n+1))

# Geometry: Re(T^(3/2)) >= a*s-3*b^2/(8*s),
# where Re T >= a, |Im T| <= b, s^2 < a.
disks = [
    ("outer", F(7,5), F(1,10), F(1183,1000), 2300),
    ("inner", F(71,50), F(2,25), F(1191,1000), 2700),
    ("model", F(259,200), F(41,200), F(1137,1000), 1070)
]
for name,a,b,s,xmin in disks:
    check(name+"_sqrt", s*s<a)
    u=a*s-F(3,8)*b*b/s
    check(name+"_x", F(157,50)*elo(4*u)>xmin)

check("real_x",F(157,50)*elo(6*F(12247,10000))>4800)

# Exact formal series in w.
# R(w)=log(1+w)/w
# J(a)=integral_0^1 (1+s*a)^(-1/3) ds
N=16
lw=[Z]+[F((-1)**(n+1),n) for n in range(1,N+1)]
r=[F((-1)**n,n+1) for n in range(N+1)]
j=[O]
bn=O
for n in range(1,N+1):
    bn*=(-F(1,3)-(n-1))/n
    j.append(bn/F(n+1))

def log_series(a):
    d=[Z]*len(a)
    for n in range(1,len(a)):
        d[n]=(n*a[n]-sum(
            k*d[k]*a[n-k] for k in range(1,n)))/n
    return d

lr, lj=log_series(r),log_series(j)

powers=[[Z]*(N+1) for _ in range(N+1)]
powers[0][0]=O
for m in range(1,N+1):
    for n in range(m,N+1):
        powers[m][n]=sum(
            powers[m-1][k]*lw[n-k]
            for k in range(n+1))

# Polynomial dictionaries:
# key (i,j) represents theta**i * H**j.
def padd(a,b,mul=1):
    c=a.copy()
    for k,v in b.items():
        c[k]=c.get(k,Z)+mul*v
    return {k:v for k,v in c.items() if v}

def pmul(a,b):
    c={}
    for (i,j),v in a.items():
        for (k,h),w in b.items():
            z=(i+k,j+h)
            c[z]=c.get(z,Z)+v*w
    return {k:v for k,v in c.items() if v}

def pnorm(a,theta,H):
    return sum((
        abs(v)*theta**i*H**j
        for (i,j),v in a.items()
    ),Z)

# Coefficients d_n of log Q(w).
D=[{}]
for n in range(1,N+1):
    d={
        (0,0):119*lr[n]+lw[n]/4,
        (0,n):F((-1)**(n+1),n)
    }
    for m in range(1,n+1):
        d[(m,0)]=(
            119*lj[m]*powers[m][n]
            -F(1,3)*F((-1)**(m+1),m)*powers[m][n]
        )
    if n==1:
        d[(0,0)]+=F(119,2)
        d[(1,0)]+=F(119,6)
    D.append({k:v for k,v in d.items() if v})

# Q(w)=exp(sum d_n*w**n).
# n*c_n=sum_{k=1}^n k*d_k*c_(n-k).
C=[{(0,0):O}]
for n in range(1,9):
    a={}
    for k in range(1,n+1):
        a=padd(a,pmul(D[k],C[n-k]),k)
    C.append({m:v/n for m,v in a.items()})

theta,H=F(4,25),F(1001,1000)

# Analytic |log Q|<120 at |w|=1/2
# gives the geometric tail after coefficient 16.
logQ=sum(
    (pnorm(D[n],theta,H)*F(1,5)**n
     for n in range(1,N+1)),Z)
logQ+=120*F(2,5)**(N+1)/(1-F(2,5))

check("log_Q_radius",logQ<F(3,2))
check("Q_sup_lt_5",ehi(F(3,2))<5)

def moment(n):
    return prod(range(120,120+n))

def polynomial_budget(theta,H,q):
    return sum((
        pnorm(C[n],theta,H)
        *moment(n)*F(1,q)**n
        for n in range(1,9)
    ),Z)

check("model_broad",
      polynomial_budget(F(9,50),F(1003,1000),1000)<F(3,4))
check("model_inner",
      polynomial_budget(theta,H,2600)<F(1,8))
check("model_outer",
      polynomial_budget(theta,H,2235)<F(1,6))

# Taylor remainder for Z~Gamma(120,1), Z<=250.
local=(
    5*F(5,2235)**9*moment(9)
    /(1-F(1250,2235))
)

# Chernoff tails Z>250, with e > 2718/1000.
markov=F(1000,2718)**125
tail_full=(
    markov*F(100,47)**120
    *(1+F(240,470)+F(120*121,470**2))
)
tail_poly=markov*sum((
    (O if n==0 else pnorm(C[n],theta,H))
    *moment(n)*F(1,2235)**n*2**(120+n)
    for n in range(9)
),Z)

check("full_gamma_remainder",
      local+tail_full+tail_poly+F(1,10**1000)
      <F(1,9000))

# Infinite theta tail, including all n>=2.
# Re x > 1587 on the outer complex disk.
check("infinite_theta_tail",
      500*F(1000,2718)**(3*1587)
      <F(1,10**1000))

# Cauchy: larger disk for B8, smaller for remainder.
sigma=F(1,8)
gap=F(1,10)-F(2,25)
bounds=[Z]+[
    factorial(k)*(
        F(3,4)/sigma**k
        +F(1,9000)/gap**k
    )
    for k in range(1,5)
]
for k,limit in enumerate([0,7,97,2400,91000]):
    if k:
        check("B_derivative_"+str(k),bounds[k]<limit)

Bmin=F(87,100)
check("B_zero_free",
      1-F(1,8)-F(1,9000)>Bmin)

d1,d2,d3,d4=7,97,2400,91000
lb2=d2/Bmin+F(d1*d1)/Bmin**2
lb3=(
    d3/Bmin+3*F(d2*d1)/Bmin**2
    +2*F(d1**3)/Bmin**3
)
lb4=(
    d4/Bmin
    +4*F(d3*d1)/Bmin**2
    +3*F(d2*d2)/Bmin**2
    +12*F(d2*d1*d1)/Bmin**3
    +6*F(d1**4)/Bmin**4
)

check("log_B_2",lb2<180)
check("log_B_3",lb3<6600)
check("log_B_4",lb4<400000)

# Explicit derivatives of L_ref-X.
# kappa^(k) and (1/x)^(k), in normalized bounds.
kap=[
    F(53,100),F(3,100),F(5,100),
    F(12,100),F(4,10)
]
xb=[1,8,67,576,5150]

a=[
    F(119,2700)*sum(
        comb(n,k)*kap[k]*xb[n-k]
        for k in range(n+1)
    )
    for n in range(5)
]
z=[F(v,1800) for v in xb]

def logarithmic_derivatives(a):
    d=1-a[0]
    return [
        a[2]/d+a[1]**2/d**2,
        a[3]/d+3*a[2]*a[1]/d**2
            +2*a[1]**3/d**3,
        a[4]/d+(4*a[3]*a[1]+3*a[2]**2)/d**2
            +12*a[2]*a[1]**2/d**3
            +6*a[1]**4/d**4
    ]

ref=[120*v for v in logarithmic_derivatives(a)]
amp=logarithmic_derivatives(z)
tmin,smin=F(71,50),F(119,100)

ref2=(
    471*F(3,4)/smin+60/tmin**2
    +amp[0]+ref[0]
)
ref3=(
    471*F(3,8)/(tmin*smin)+120/tmin**3
    +amp[1]+ref[1]
)
ref4=(
    471*F(9,16)/(tmin*tmin*smin)
    +360/tmin**4+amp[2]+ref[2]
)

check("reference_2",ref2<550)
check("reference_3",ref3<2300)
check("reference_4",ref4<20000)

# P=X'', e=(L''-P)/P.
pfunc=36*tmin-3/smin
check("P_lower",2700*pfunc>130000)
check("Fprime_F",F(37)/pfunc<F(77,100))
check("log_P_2",
      F(13,5)+1/pfunc+F(77,100)**2<F(7,2))
check("Pprime_P",8+F(77,100)<9)
check("Psecond_P",
      64+F(13,5)+16*F(77,100)+1/pfunc<80)

d2,d3,d4=730,8900,420000
e0=F(d2,130000)
e1=F(d3+9*d2,130000)
e2=F(d4+18*d3+242*d2,130000)
G=F(7,2)+e2/(1-e0)+e1**2/(1-e0)**2

check("log_Lpp_2_LT_10",G<10)

# Independent Rouche test for inversion of L'.
h=F(1,25)
vmin=F(767,100)*h-F(3,2)*h*h
vmax=8*h+F(3,2)*h*h
circle=vmin-(ehi(vmax)-1-vmax)
check("Rouche_circle_gt_49_over_200",
      circle>F(49,200))

check("sqrt_curvature_ratio",
      1+F(5,2)/F(73,10)**2
      +F(730)/(F(73,10)**2*4800)
      <F(103,100)**2)

target=(
    16*F(103,100)/69
    +F(730)*h/(F(73,10)*4800)
)
check("Rouche_target_lt_6_over_25",target<F(6,25))
check("Rouche_passes",circle>target)

# Mixed kernel and 100x100 norm.
check("mixed_U_bound",
      ehi(F(10,625))-1<F(17,1000))

rcoef=F(5,8)
series=sum((
    rcoef**k/F(k+1) for k in range(1,101)
),Z)
series+=rcoef**101/(F(102)*(1-rcoef))

Rnorm=100*F(17,1000)*series**2
check("kernel_R_norm",Rnorm<F(3,5))
check("matrix_error",ehi(F(3,5))-1<F(9,10))

print("REMAINDER",float(local))
print("LOG_B_FOURTH",float(lb4))
print("LOG_LPP_SECOND",float(G))
print("ROUCHE_CIRCLE",float(circle))
print("ROUCHE_TARGET",float(target))
print("KERNEL_R_NORM",float(Rnorm))
print("ALL_RATIONAL_TESTS_PASS")

# Extra checks for the holomorphic resummation (identity theorem on T).
check("angle_x_outer", F(79,100)<F(4,5) and F(79,100)**2>36*F(69,40)*F(1,10)**2)
check("theta_outer", F(1)/(4*F(7,5)*F(1183,1000)) < F(4,25))
check("theta_model", F(1)/(4*F(259,200)*F(1137,1000)) < F(9,50))
check("rescaled_denominators", min(2300-119*F(53,100)-2235,2700-119*F(53,100)-2600,1070-119*F(53,100)-1000)>0)
check("theta_real_part", 2300*(1-F(4,5)**2/2+F(4,5)**4/24-F(4,5)**6/720)>1587)
check("log_small_w", elo(F(7,10)) > 2 and elo(F(13,25)) > F(5,3))
check("Q_outer_damping", 119*F(53,100)/2235<F(3,100))
