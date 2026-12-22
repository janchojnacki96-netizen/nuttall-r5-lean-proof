#!/usr/bin/env python3
"""S03/R t=0 full-theta rank 13..40; independently regenerated rigorous moment
intervals, interval-verified integer congruence, and portable exact certificate.
Only Python 3 + mpmath 1.3.0; analytic estimates in README.md.
"""
import argparse, hashlib, json, math, platform, sys, time
from fractions import Fraction as F
from pathlib import Path
from mpmath import mp,iv,__version__ as MPMATH_VERSION

D=Path(__file__).resolve().parent
P=argparse.ArgumentParser()
P.add_argument('--max-rank',type=int,default=40)
P.add_argument('--order',type=int,default=112)
P.add_argument('--mp-dps',type=int,default=310)
P.add_argument('--iv-dps',type=int,default=310)
P.add_argument('--small-pow',type=int,default=12)
P.add_argument('--qbits',type=int,default=500)
P.add_argument('--data',default='certificate.json')
args=P.parse_args(); N=args.max_rank; ORDER=args.order
assert 13<=N<=40 and args.small_pow>=4 and args.small_pow<=25 and ORDER>=96
assert ORDER>=112, 'Current analytic error bound 2^-575 requires >=112 nodes'
T0=time.monotonic(); mp.dps=args.mp_dps;iv.dps=args.iv_dps
ROOT_BITS=650;J_BITS=1040;B_BITS=J_BITS-100+8*(2*N-2);Q_BITS=args.qbits
Q_MIN=120-(2*N-2);Q_MAX=120
ONE=iv.mpf(1);TWO=iv.mpf(2);ZERO=iv.mpf(0);PI=iv.pi
GAUSS_ERR=iv.mpf(2)**(-575)
FAR_ERR=iv.mpf(2)**(-1900)
THETA_REM=iv.mpf(2)**(-1000)

# Exact rational checks for the stated global analytic bounds.
def e_lower(x,terms=40):return sum((x**k/F(math.factorial(k)) for k in range(terms)),F(0))
def e_upper(x,terms=40):
    p=sum((x**k/F(math.factorial(k)) for k in range(terms+1)),F(0))
    nxt=x**(terms+1)/F(math.factorial(terms+1))
    return p+nxt/(1-x/F(terms+2))
assert e_lower(F(3,4),16)>2
assert e_lower(F(7),40)>1000
assert e_lower(F(8),40)>2000
assert e_upper(F(2),36)<8
assert 25**119 < 16**119 *2**80
assert 3**119 < 2**(119+70)
assert 40*2**1000*3**768 < 8**768
assert 2**(1900+74)*3**1500 < 8**1500
assert 4 * (2**90)*F(1,8)**(2*ORDER) < F(1,2**575)
# Real-argument bound: phi(u)<1 for u>=0 (see README and code bound).
assert 20 * (F(1,22)+2*F(1,2000)) < 1
assert e_lower(F(31,10),20)>22
assert e_lower(F(42,5),40)>2000
print('S03_R_SAME_FULL_THETA t=0 alpha=3/2 m=120',flush=True)
print('PYTHON',platform.python_version(),'MPMATH',MPMATH_VERSION,'IV_DPS',args.iv_dps,'MP_DPS',args.mp_dps,flush=True)
print('PARAM',vars(args),'ROOT_BITS',ROOT_BITS,'J_BITS',J_BITS,'B_BITS',B_BITS,flush=True)
print('ANALYTIC_BOUNDS_RATIONAL_CHECKS PASSED',flush=True)

# Exact integer Legendre sign test for P_ORDER(a/2^ROOT_BITS)
def sign_legendre_at(a):
    den=1<<ROOT_BITS;s0,s1=1,a
    for k in range(2,ORDER+1):
        s0,s1=s1,(2*k-1)*a*s1-(k-1)**2 *den*den*s0
    return (s1>0)-(s1<0)

def interval_dyadic(lo,hi,bits):
    d=iv.mpf(1<<bits)
    L=iv.mpf(lo)/d;U=iv.mpf(hi)/d
    return iv.mpf([L.a,U.b])

mp_roots,_=mp.gauss_quadrature(ORDER,'legendre')
nodes=[]
for i in range(ORDER):
    a=int(mp.floor(mp_roots[i]*(1<<ROOT_BITS)))
    low,high=a-1,a+2
    assert sign_legendre_at(low)*sign_legendre_at(high)<0,(i,'Legendre roots not certified')
    assert -(1<<ROOT_BITS)<low<high<(1<<ROOT_BITS)
    if i:assert low>nodes[-1][1], 'root brackets must be disjoint'
    X=interval_dyadic(low,high,ROOT_BITS)
    p0,p1=ONE,X
    for k in range(2,ORDER+1):p0,p1=p1,((2*k-1)*X*p1-(k-1)*p0)/k
    derivative=ORDER*(p0-X*p1)/(ONE-X**2)
    w=TWO/((ONE-X**2)*derivative**2)
    assert w.a>0
    nodes.append((low,high,X,w))
weight_sum=sum((x[3] for x in nodes),ZERO)
assert weight_sum.a<=2<=weight_sum.b
print('LEGENDRE_CERTIFIED_ALL',len(nodes),'ROOT_SIGNS_EXACT_INTEGER True WEIGHTS_POSITIVE True',flush=True)

# Dyadic geometric panels [2^-small_pow, 1/8] plus uniform [1/8, 3/2].
# Each panel satisfies (halfwidth)/(analytic_radius) <= 1/8.
panels=[]
for k in range(args.small_pow,3,-1):
    a=F(1,2**k)
    for i in range(8):
        lo=a*(1+F(i,8));hi=a*(1+F(i+1,8))
        c=(lo+hi)/2;r=c/2
        assert (hi-lo)/2/r <=F(1,8)
        panels.append((lo,hi))
for i in range(88):
    lo=F(1,8)+F(i,64);hi=lo+F(1,64);c=(lo+hi)/2
    assert (hi-lo)/2/F(1,16)<=F(1,8)
    panels.append((lo,hi))
assert panels[0][0]==F(1,2**args.small_pow) and panels[-1][1]==F(3,2)
assert all(panels[i][1]==panels[i+1][0] for i in range(len(panels)-1))
print('PANELS',len(panels),'MAIN_INTERVAL',str(panels[0][0]),str(panels[-1][1]),'GAUSS_ERR<2^-575',flush=True)
Jcalc={q:ZERO for q in range(Q_MIN,Q_MAX+1)}
for panel_index,(lo,hi) in enumerate(panels):
    c=iv.mpf(lo.numerator)/lo.denominator/2+iv.mpf(hi.numerator)/hi.denominator/2
    hw=iv.mpf((hi-lo).numerator)/((hi-lo).denominator*2)
    for _,__,x,w in nodes:
        s=c+hw*x
        u=s*iv.sqrt(s)
        z=PI*iv.exp(4*u)
        eu=iv.exp(u)
        ph=ZERO
        for n in range(1,16):
            X=z*n*n
            ph+=eu*X*(2*X-3)*iv.exp(-X)
        assert ph.a>0,(panel_index,'theta positivity')
        ph+=iv.mpf([0,THETA_REM.b])
        term=(hw*w)*ph*s**(Q_MIN-1)
        for q in Jcalc:
            Jcalc[q]+=term
            term*=s
    if (panel_index+1)%16==0 or panel_index+1==len(panels):
        print('PANELS_DONE',panel_index+1,'/',len(panels),'ELAPSED_S',round(time.monotonic()-T0,2),flush=True)

# Convert outward rounded mp intervals to exact integers enclosing J*2^J_BITS.
def endpoint_int(raw,upper):
    sign,mantissa,exponent,bits=raw
    z=-mantissa if sign else mantissa
    e=exponent+J_BITS
    if e>=0:return z<<e
    den=1<<(-e)
    return -((-z)//den) if upper else z//den

jint={}
for q in range(Q_MIN,Q_MAX+1):
    sm=iv.mpf(2)**(-args.small_pow*q)/q
    J=Jcalc[q]+iv.mpf([-GAUSS_ERR.b,GAUSS_ERR.b])+iv.mpf([0,(sm+FAR_ERR).b])
    lo=endpoint_int(J._mpi_[0],False);hi=endpoint_int(J._mpi_[1],True)
    assert 0<lo<=hi
    jint[q]=(lo,hi)
    widthbits=(hi-lo).bit_length()-J_BITS
    if q in (Q_MIN,Q_MIN+1,60,80,100,110,120):
        print('J',q,'MID',iv.nstr(J,25),'WIDTH_ABS_LOG2_CEIL',widthbits,flush=True)
print('CERTIFIED_FULL_THETA_MOMENTS',len(jint),'RANGE',Q_MIN,Q_MAX,flush=True)

# Positive exact change A = 2^100 *119! *D H D, D_ii = 2^(-8i).
# A_(i,j) = 119!/(119-i-j)! * 2^(100-8(i+j)) * J_(120-i-j).
# Since denominators are 2^J_BITS, represent A by [lo,hi]/2^B_BITS.
LO=[];HI=[]
for k in range(2*N-1):
    q=120-k
    f=math.factorial(119)//math.factorial(q-1)
    e=B_BITS+100-8*k-J_BITS
    assert e>=0
    L,U=jint[q]
    LO.append((L*f)<<e); HI.append((U*f)<<e)
MID=[(l+u)//2 for l,u in zip(LO,HI)]
RAD=[max(c-l,u-c) for l,u,c in zip(LO,HI,MID)]

# Non-rigorous pilot only to choose dyadic Q; signed status NOT inherited.
mp.dps=args.mp_dps
A=mp.matrix(N);sc=mp.mpf(2)**B_BITS
for i in range(N):
    for j in range(N):A[i,j]=mp.mpf(MID[i+j])/sc
L=mp.eye(N);piv=[]
for i in range(N):
    for j in range(i):
        L[i,j]=(A[i,j]-sum(L[i,k]*piv[k]*L[j,k] for k in range(j)))/piv[j]
    d=A[i,i]-sum(L[i,k]**2*piv[k] for k in range(i))
    print('PILOT_PIVOT',i+1,'SIGN',1 if d>0 else (-1 if d<0 else 0),
          'LOG10_ABS',float(mp.log10(abs(d))) if d else 'ZERO',flush=(i%5==4 or i==N-1))
    if d==0 or (-1)**i*d<=0:
        print('PILOT_FIRST_UNRESOLVED_RANK',i+1,flush=True)
        sys.exit(3)
    piv.append(d)
R=mp.eye(N)
for i in range(N):
    for j in range(i):R[i,j]=-sum(L[i,k]*R[k,j] for k in range(j,i))
DQ=1<<Q_BITS
Q_INT=[]
for i in range(N):
    nrm=mp.sqrt(abs(piv[i]))
    Q_INT.append([int(mp.nint(R[i,j]*DQ/nrm)) for j in range(i+1)])
assert all(row[-1]>0 for row in Q_INT)
print('PILOT_CONGRUENCE_PROPOSAL',N,'ROWS','Q_BITS',Q_BITS,flush=True)

# Exact integer algebra. Use integer Hankel data; no floating point sign decisions.
C=[];E=[]
for i in range(N):
    ci=[];ei=[]
    for j in range(N):
        center=rad=0
        for a,x in enumerate(Q_INT[i]):
            for b,y in enumerate(Q_INT[j]):
                center+=x*y*MID[a+b]
                rad+=abs(x*y)*RAD[a+b]
        ci.append(center);ei.append(rad)
    C.append(ci);E.append(ei)
DEN=1<<(B_BITS+2*Q_BITS)
margins=[]; first_bad=None
for i in range(N):
    m=(-1)**i*C[i][i]-E[i][i]-sum(abs(C[i][j])+E[i][j] for j in range(N) if i!=j)
    margins.append(m)
    if m<=0 and first_bad is None:first_bad=i+1
    dec_floor=m*10**12//DEN
    print('ROW',i+1,'EXPECTED_DIAG_SIGN',(-1)**i,'EXACT_MARGIN_POSITIVE',m>0,
          'MARGIN_GT_9_10',10*m>9*DEN,'MARGIN_FLOOR_12DEC',f'{dec_floor//10**12}.{dec_floor%10**12:012d}',flush=True)

payload={
 'case':'S03/R full theta alpha=3/2 r=100 m=120 t=0 j=13..'+str(N),
 'n':N,'min_q':Q_MIN,'max_q':Q_MAX,'j_scale_bits':J_BITS,'b_scale_bits':B_BITS,'q_scale_bits':Q_BITS,
 'moments_J':{str(k):[str(v[0]),str(v[1])] for k,v in jint.items()},
 'q_lower_triangular':[[str(a) for a in row] for row in Q_INT],
 'gauss_order':ORDER,'panels':len(panels),'analytic_gauss_err_bits':575,
 'analytic_far_err_bits':1900,'analytic_theta_tail_bits':1000,
 'small_cutoff_pow':args.small_pow,'legendre_bracket_bits':ROOT_BITS,
 'first_nonpositive_row':first_bad,
 'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
}
p=D/args.data;p.write_text(json.dumps(payload,indent=2,sort_keys=True)+'\n')
print('CERT_DATA',p.name,'SHA256',hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
if first_bad is None:
    for j in range(13,N+1):
        print('CERTIFIED_SIGNED_RANK',j,'SIGMA',(-1)**(j*(j-1)//2),'POSITIVE True',flush=True)
else:print('FIRST_UNRESOLVED_ROW',first_bad,flush=True)
print('TOTAL_SECONDS',round(time.monotonic()-T0,2),flush=True)
if first_bad is not None:sys.exit(4)
