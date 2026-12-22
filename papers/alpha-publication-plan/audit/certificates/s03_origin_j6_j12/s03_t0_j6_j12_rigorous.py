#!/usr/bin/env python3
"""S03/R: alpha=3/2, r=100, m=120: t=0 and j=6..12 only.

Rebuild the SAME certified J_q moment family used for the previous j=3..5
certificate (72x48 Gauss, certified nodes, outward interval functions, theta
n=1..8 plus positive analytic infinite remainder), extended to q=98..120.
Generate dyadic Q via a NONRIGOROUS numeric pilot; prove the signed congruence
by unbounded Python integer matrix products and exact dominance inequalities.

Requires Python 3 and mpmath 1.3.0 with correctly outward-rounded iv.
Files generated: s03_t0_j6_j12_data.json, s03_t0_j6_j12_rigorous.log (via tee).
No repository modifications, no Lean/CI/Work/Codex.
"""
import hashlib
import json
import math
import platform
import time
from fractions import Fraction
from pathlib import Path
from mpmath import iv, mp, __version__ as MPMATH_VERSION

T0=time.monotonic()
D=Path(__file__).resolve().parent
mp.dps=205
iv.dps=135
ORDER=48
ROOT_BITS=190
J_BITS=384
Q_BITS=224
B_BITS=460
PANELS=72
Q_MIN,Q_MAX=98,120
N=12
PI=iv.pi
ZERO=iv.mpf(0)
ONE=iv.mpf(1)
TWO=iv.mpf(2)
HALF=ONE/128
THETA_REM=TWO**(-320)
GAUSS_ERR=TWO**(-230)
FAR_ERR=TWO**(-380)

def lower_exp(x,terms=12):
    return sum((x**k / math.factorial(k) for k in range(terms)),Fraction(0))

def upper_exp(x,order=12):
    p=sum((x**k / math.factorial(k) for k in range(order+1)),Fraction(0))
    next_term=x**(order+1)/math.factorial(order+1)
    return p+next_term/(1-x/Fraction(order+2))

# Exact rational checks of every advertised numerical analytic bound.
assert lower_exp(Fraction(3,4)) > 2
assert lower_exp(Fraction(31,10)) > 22
assert lower_exp(Fraction(42,5)) > 2000
assert lower_exp(Fraction(11,2)) > 200
assert upper_exp(Fraction(8,5)) < 5
assert upper_exp(Fraction(2)) < 8
assert 21**119 < 16**119 * 2**47
assert 5**119 < 4**119 * 2**40
assert 40*2**320*3**234 < 8**234
assert 2**424 * 3**300 < 8**300
assert 2*Fraction(9,8)*Fraction(8,7)*2**56*Fraction(1,8)**96 < Fraction(1,2**230)
print('ANALYTIC_CONSTANTS_CHECKED_EXACT_RATIONAL True',flush=True)

def exact_legendre_sign_at_num(a):
    """Integer sign of P_48(a/2^190), using S_k=k! *2^(190k)* P_k."""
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

roots_approx,_=mp.gauss_quadrature(ORDER,'legendre')
nodes=[]
for i in range(ORDER):
    x=roots_approx[i]
    a=int(mp.floor(x*(1<<ROOT_BITS)))
    low,high=a-1,a+2
    assert exact_legendre_sign_at_num(low)*exact_legendre_sign_at_num(high)<0
    if i:assert low>nodes[-1][0]
    X=iv_from_dyadic_bracket(low,high,ROOT_BITS)
    p0,p1=ONE,X
    for k in range(2,ORDER+1):
        p0,p1=p1,((2*k-1)*X*p1-(k-1)*p0)/k
    derivative=ORDER*(p0-X*p1)/(ONE-X**2)
    weight=TWO/((ONE-X**2)*(derivative**2))
    assert weight.a>0
    nodes.append((low,high,X,weight))
weight_sum=sum((v[3] for v in nodes),ZERO)
assert weight_sum.a<=2<=weight_sum.b
print('PYTHON',platform.python_version(),'MPMATH',MPMATH_VERSION,'IV_DPS',iv.dps,flush=True)
print('GAUSS_ORDER',ORDER,'CERTIFIED_ROOTS',len(nodes),'EXACT_INTEGER_ROOT_SIGN_BRACKETS',True,flush=True)
print('PANELS',PANELS,'INTERVAL','[1/8,5/4]','Q_RANGE',Q_MIN,Q_MAX,flush=True)
print('GAUSS_TOTAL_ABSOLUTE_ERROR_LT_2^-230',True,flush=True)
print('THETA_N_GE_9_POINTWISE_LT_2^-320',True,flush=True)

Q={q:ZERO for q in range(Q_MIN,Q_MAX+1)}
for panel in range(PANELS):
    center=ONE/8 + iv.mpf(2*panel+1)/128
    for _,__,x,w in nodes:
        s=center+HALF*x
        u=s*iv.sqrt(s)
        z=PI*iv.exp(4*u)
        eu=iv.exp(u)
        ph=ZERO
        for n in range(1,9):
            X=z*n*n
            ph+=eu*X*(2*X-3)*iv.exp(-X)
        assert ph.a>0
        ph+=iv.mpf([0,THETA_REM.b])
        term=(HALF*w)*ph*s**(Q_MIN-1)
        for q in Q:
            Q[q]+=term
            term*=s
    if (panel+1)%12==0:
        print('PANELS_DONE',panel+1,'/',PANELS,'ELAPSED_S',round(time.monotonic()-T0,2),flush=True)

J={}
for q in Q:
    small=(ONE/8)**q / q
    J[q]=Q[q]+iv.mpf([-GAUSS_ERR.b,GAUSS_ERR.b])+iv.mpf([0,(small+FAR_ERR).b])
    assert J[q].a>0
    print('J',q,iv.nstr(J[q],25),'WIDTH_UPPER',iv.nstr(J[q].b-J[q].a,7),flush=True)

# Capture provably outward endpoints as exact dyadic integers in 2^-384 units.
def scaled_endpoint(raw,upper):
    sign,mantissa,exponent,bits=raw
    z=-mantissa if sign else mantissa
    e=exponent+J_BITS
    if e>=0:return z<<e
    den=1<<(-e)
    return -((-z)//den) if upper else z//den

jint={q:(scaled_endpoint(J[q]._mpi_[0],False),scaled_endpoint(J[q]._mpi_[1],True)) for q in Q}
assert all(0<a<=b for a,b in jint.values())

# Exact interval matrix A_{ij}=2^100 * 119! * M_{120-i-j} /256^(i+j).
# All entries share denominator 2^B_BITS (460): k=i+j <=22 and
# A_ij=(119!/(q-1)!) J_q *2^(100-8k), q=120-k.
# Since J_q enclosure is integers / 2^384, multiplying by 2^76 makes
# every A_ij bound an integer / 2^460 even for k=22.
B_LO=[];B_HI=[]
for k in range(2*N-1):
    q=120-k
    mult=math.factorial(119)//math.factorial(q-1)
    assert mult*math.factorial(q-1)==math.factorial(119)
    factor=mult<< (176-8*k)
    l,u=jint[q]
    B_LO.append(l*factor)
    B_HI.append(u*factor)
B_MID=[(l+u)//2 for l,u in zip(B_LO,B_HI)]
B_RAD=[max(c-l,u-c) for l,u,c in zip(B_LO,B_HI,B_MID)]

# The floating-point algorithm is solely for *proposing* lower-triangular Q.
# None of its pivot signs is used as a certificate.
scale=mp.mpf(2)**B_BITS
B=mp.matrix(N)
for i in range(N):
    for j in range(N):
        B[i,j]=mp.mpf(B_MID[i+j])/scale
L=mp.eye(N)
V=[]
for i in range(N):
    for j in range(i):
        L[i,j]=(B[i,j]-sum(L[i,k]*V[k]*L[j,k] for k in range(j)))/V[j]
    d=B[i,i]-sum(L[i,k]**2*V[k] for k in range(i))
    assert (-1)**i*d>0,('pilot_failed',i,mp.nstr(d,10))
    V.append(d)
R=mp.eye(N)
for i in range(N):
    for j in range(i):
        R[i,j]=-sum(L[i,k]*R[k,j] for k in range(j,i))
DQ=1<<Q_BITS
Q_INT=[]
for i in range(N):
    norm=mp.sqrt(abs(V[i]))
    Q_INT.append([int(mp.nint(R[i,j]*DQ/norm)) for j in range(i+1)])
assert all(Q_INT[i][i]>0 for i in range(N))
print('CONGRUENCE_PROPOSAL_PREPARED',N,'ROWS','Q_BITS',Q_BITS,flush=True)

# Exact *integer* validation of every entry and the full signed matrix.
# C_ij +/- RAD_ij encloses 2^(B_BITS + 2Q_BITS)*(Q A Q^T)_ij.
C=[];RAD=[]
for i in range(N):
    ci=[];ri=[]
    for j in range(N):
        v=r=0
        for a,x in enumerate(Q_INT[i]):
            for b,y in enumerate(Q_INT[j]):
                v+=x*y*B_MID[a+b]
                r+=abs(x*y)*B_RAD[a+b]
        ci.append(v);ri.append(r)
    C.append(ci);RAD.append(ri)
TOTAL_DEN=1<<(B_BITS+2*Q_BITS)
margins=[]
for i in range(N):
    s=(-1)**i
    margin=s*C[i][i]-RAD[i][i]-sum(abs(C[i][j])+RAD[i][j] for j in range(N) if j!=i)
    margins.append(margin)
    print('ROW',i+1,'EXPECTED_DIAG_SIGN',s,'EXACT_MARGIN_POSITIVE',margin>0,
          'EXACT_MARGIN_GT_9_10',10*margin>9*TOTAL_DEN,flush=True)
    if margin<=0:raise RuntimeError('FIRST_UNRESOLVED_ROW '+str(i+1))
assert all(m>0 for m in margins)
for j in range(6,13):
    sigma=(-1)**(j*(j-1)//2)
    print('RANK',j,'SIGMA',sigma,'SIGNED_DETERMINANT_POSITIVE_BY_CONGRUENCE',True,
          'STRICT_ROW_DOMINANCE_ALL_PREFIX_ROWS',True,flush=True)
print('MIN_MARGIN_GT_9_10',10*min(margins)>9*TOTAL_DEN,flush=True)

# The portable data file contains only exact integers; independent verifier
# checks the completed congruence without any floating point or integration.
data={
 'case':'S03/R: t=0, full theta, alpha=3/2, r=100, m=120, j=6..12',
 'j_scale_bits':J_BITS,'b_scale_bits':B_BITS,'q_scale_bits':Q_BITS,
 'n':N,'moments_J_98_to_120':{str(k):[str(a),str(b)] for k,(a,b) in jint.items()},
 'q_lower_triangular':[[str(a) for a in row] for row in Q_INT],
 'integral_error_bits':230,'theta_tail_bits':320,'far_tail_bits':380,
 'gauss_order':ORDER,'panels':PANELS,'certified_legendre_bracket_bits':ROOT_BITS,
 'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
}
path=D/'s03_t0_j6_j12_data.json'
path.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
print('CERTIFIED_ONLY_t0_RANKS_6_TO_12',True,flush=True)
print('DATA_FILE',path.name,'SHA256',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
print('CODE_SHA256',hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
print('ELAPSED_SECONDS',round(time.monotonic()-T0,2),flush=True)
