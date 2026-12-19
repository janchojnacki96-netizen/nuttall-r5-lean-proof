#!/usr/bin/env python3
"""S03/R: rigorous t=0 signs for j=3,4,5; alpha=3/2, m=120.

Uses exactly certified Gauss-Legendre 48-node brackets, directed mpmath
interval evaluations, and integer-only determinant bounds. Analytic errors:
 - complex Taylor remainder for the full theta on 72 panels: < 2^-230
 - omitted theta n>=9 at real nodes: [0,2^-320]
 - s in [0,1/8]: 0 <= integral < 2^(-3q)/q
 - s in [5/4,infinity): 0 <= integral < 2^-380
Proof of estimates: s03_t0_j3_j5_proof.md.
No reliance on archived origin data / first two terms / sign at t>0.
"""
import hashlib
import itertools
import math
import platform
import sys
import time
from pathlib import Path
from fractions import Fraction
from mpmath import iv, mp, __version__ as MPMATH_VERSION

T0=time.monotonic()
mp.dps=180
iv.dps=135
ORDER=48
ROOT_BITS=190
SCALE_BITS=384
PANELS=72
Q_RANGE=range(112,121)
PI=iv.pi
ZERO=iv.mpf(0)
ONE=iv.mpf(1)
TWO=iv.mpf(2)
D=ONE/64
HALF=ONE/128
THETA_REM=TWO**(-320)
GAUSS_ERR=TWO**(-230)
FAR_ERR=TWO**(-380)

# Exact rational validations of all numerical constants used in the
# analytic estimates. Standard inequalities 3<pi<22/7 and e>8/3
# are the only external constants.
def lower_exp(x,terms=12):
    return sum((x**k / math.factorial(k) for k in range(terms)),Fraction(0))

def upper_exp(x,order=12):
    p=sum((x**k / math.factorial(k) for k in range(order+1)),Fraction(0))
    next_term=x**(order+1)/math.factorial(order+1)
    return p+next_term/(1-x/Fraction(order+2))

assert lower_exp(Fraction(3,4)) > 2                # exp(3/4)>2
assert lower_exp(Fraction(31,10)) > 22             # exp(3.1)>22
assert lower_exp(Fraction(42,5)) > 2000            # exp(8.4)>2000
assert lower_exp(Fraction(11,2)) > 200             # exp(5.5)>200
assert upper_exp(Fraction(8,5)) < 5               # exp(1.6)<5
assert upper_exp(Fraction(2)) < 8                 # exp(2)<8
assert 21**119 < 16**119 * 2**47                # bound |z|^(q-1)
assert 5**119 < 4**119 * 2**40                  # bound large-s weight
assert 40*2**320*3**234 < 8**234                # tail n>=9
assert 2**424 * 3**300 < 8**300                # large-s error
assert 2 * Fraction(9,8) * Fraction(8,7) * 2**56 * Fraction(1,8)**96 < Fraction(1,2**230)
print('ANALYTIC_CONSTANTS_CHECKED_EXACT_RATIONAL',True,flush=True)

def exact_legendre_sign_at_num(a):
    """Integer sign of P_48(a/2^ROOT_BITS), no floating point."""
    den=1<<ROOT_BITS
    s0,s1=1,a
    for k in range(2,ORDER+1):
        sk=(2*k-1)*a*s1-(k-1)**2 * den*den*s0
        s0,s1=s1,sk
    return (s1>0)-(s1<0)

def iv_from_dyadic_bracket(lo,hi,bits):
    base=iv.mpf(1<<bits)
    lower=iv.mpf(lo)/base
    upper=iv.mpf(hi)/base
    return iv.mpf([lower.a,upper.b])

roots_approx,ignore_weights=mp.gauss_quadrature(ORDER,'legendre')
nodes=[]
for i in range(ORDER):
    x=roots_approx[i]
    a=int(mp.floor(x*(1<<ROOT_BITS)))
    low,high=a-1,a+2
    assert exact_legendre_sign_at_num(low)*exact_legendre_sign_at_num(high)<0
    if i: assert low>nodes[-1][0]
    X=iv_from_dyadic_bracket(low,high,ROOT_BITS)
    # three-term recurrence; all evaluations are outward-rounded.
    p0,p1=ONE,X
    for k in range(2,ORDER+1):
        p0,p1=p1,((2*k-1)*X*p1-(k-1)*p0)/k
    derivative=ORDER*(p0-X*p1)/(ONE-X**2)
    weight=TWO/((ONE-X**2)*(derivative**2))
    assert weight.a>0, i
    nodes.append((low,high,X,weight))
weight_sum=sum((v[3] for v in nodes),ZERO)
assert weight_sum.a<=2<=weight_sum.b
print('PYTHON',platform.python_version(),'MPMATH',MPMATH_VERSION,'IV_DPS',iv.dps,flush=True)
print('GAUSS_ORDER',ORDER,'CERTIFIED_ROOTS',len(nodes),'EXACT_INTEGER_ROOT_SIGN_BRACKETS',True,flush=True)
print('PANELS',PANELS,'INTERVAL','[1/8,5/4]',flush=True)
print('GAUSS_TOTAL_ABSOLUTE_ERROR_LT_2^-230',True,flush=True)
print('THETA_N_GE_9_POINTWISE_LT_2^-320',True,flush=True)
print('LOW_S_AND_UPPER_S_TAILS',True,flush=True)

Q={q:ZERO for q in Q_RANGE}
for panel in range(PANELS):
    center=ONE/8 + iv.mpf(2*panel+1)/128
    for _,__,x,w in nodes:
        s=center+HALF*x
        u=s*iv.sqrt(s)
        z=PI*iv.exp(4*u)
        eu=iv.exp(u)
        ph=ZERO
        for n in range(1,9):
            X=z*(n*n)
            ph+=eu*X*(2*X-3)*iv.exp(-X)
        assert ph.a>0
        ph+=iv.mpf([0,THETA_REM.b])
        term=(HALF*w)*ph*s**111
        for q in Q_RANGE:
            Q[q]+=term
            term*=s
    if (panel+1)%12==0:
        print('QUADRATURE_PANELS_DONE',panel+1,'/',PANELS,'ELAPSED_S',round(time.monotonic()-T0,2),flush=True)

# Exact rational Gauss error, explicit analytic small-s integral and far-s tail.
J={}
for q in Q_RANGE:
    small=(ONE/8)**q / q
    J[q]=Q[q]+iv.mpf([-GAUSS_ERR.b,GAUSS_ERR.b])+iv.mpf([0,(small+FAR_ERR).b])
    assert J[q].a>0
    print('J_'+str(q),iv.nstr(J[q],26),'WIDTH_UPPER',iv.nstr(J[q].b-J[q].a,8),flush=True)

# Map directed mp interval endpoints to exact signed integers enclosing
# (J_q * 2^SCALE_BITS). Thus every subsequent operation is integer exact.
def scaled_endpoint(raw,upper):
    sign,mantissa,exponent,bits=raw
    z=-mantissa if sign else mantissa
    e=exponent+SCALE_BITS
    if e>=0: return z<<e
    den=1<<(-e)
    return -((-z)//den) if upper else z//den

jint={}
fac119=math.factorial(119)
for q in Q_RANGE:
    lo=scaled_endpoint(J[q]._mpi_[0],False)
    hi=scaled_endpoint(J[q]._mpi_[1],True)
    assert lo>0 and hi>=lo
    mult=fac119//math.factorial(q-1)
    assert fac119%math.factorial(q-1)==0
    jint[q]=(lo*mult,hi*mult)

# Matrix entries are intervals for 2^384 *119! * M_{120-a-b}.
# Leibniz sign terms: interval positive products; lower and upper computed
# with Python unbounded signed integers only. No mp arithmetic in signs.
def det_int_interval(j):
    L=0;U=0
    for perm in itertools.permutations(range(j)):
        lo=1;hi=1
        for i,k in enumerate(perm):
            a,b=jint[120-i-k]
            lo*=a;hi*=b
        inv=sum(perm[i]>perm[k] for i in range(j) for k in range(i+1,j))
        if inv%2==0:
            L+=lo;U+=hi
        else:
            L-=hi;U-=lo
    assert L<=U
    return L,U

def as_decimal_fraction(n,d):
    return mp.nstr(mp.mpf(n)/mp.mpf(d),26)

for j,ratio_exp in [(3,21),(4,40),(5,64)]:
    lo,hi=det_int_interval(j)
    sigma=(-1)**(j*(j-1)//2)
    signed_lo,signed_hi=(lo,hi) if sigma==1 else (-hi,-lo)
    diag_lo=diag_hi=1
    for i in range(j):
        a,b=jint[120-2*i]
        diag_lo*=a;diag_hi*=b
    is_pos=(signed_lo>0)
    ratio_cert=(signed_lo<<ratio_exp)>diag_hi
    print('RANK',j,'SIGMA',sigma,'SIGNED_DET_LOWER_POSITIVE',is_pos,
          'SIGNED_RATIO_GT_2^-'+str(ratio_exp),ratio_cert,
          'EXACT_INTEGER_DELTA_POSITIVE',((signed_lo<<ratio_exp)-diag_hi)>0,flush=True)
    print('RANK',j,'RATIO_CERTIFIED_DECIMAL',
          '['+as_decimal_fraction(signed_lo,diag_hi)+','+
          as_decimal_fraction(signed_hi,diag_lo)+']',flush=True)
    if not (is_pos and ratio_cert):
        raise RuntimeError('No interval certificate at j='+str(j))
print('CERTIFIED_ONLY_ORIGIN_RANKS_3_4_5',True,flush=True)
print('ELAPSED_SECONDS',round(time.monotonic()-T0,2),flush=True)
print('CODE_SHA256',hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
