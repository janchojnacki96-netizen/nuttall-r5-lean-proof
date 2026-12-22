#!/usr/bin/env python3
"""S03/R: independent exact-integer first-positive-cell validator.

Does not calculate any new t=0 signs or moments numerically. Uses the independently
computed exact source intervals and the SAME Q as the S03/R t=0 j=81..100
certificate. Revalidates its integer margin as a prerequisite, then proves a
uniform perturbation bound for all 1<=j<=100 over [0,h].

Required files in same directory: certificate.json, moments_1_120.json.
Only Python standard library (integer arithmetic). The included README provides
analytic proofs of the exact rational bounds for f and g used below.
"""
from pathlib import Path
import hashlib, json, math, sys
from fractions import Fraction as Fr
sys.set_int_max_str_digits(0)
D=Path(__file__).resolve().parent
raw=(D/'certificate.json').read_bytes()
obj=json.loads(raw)
src=(D/'moments_1_120.json').read_bytes()
orig=json.loads(src)
assert obj['N']==100 and obj['j_scale_bits']==orig['j_scale_bits']==1200
assert obj['moment_source_sha256']==hashlib.sha256(src).hexdigest()
assert obj['b_scale_bits']==2684 and obj['q_scale_bits']==1200
assert obj['cauchy_radius']=='1/8'
assert int(obj['cauchy_tail_bits'])>=5000
assert int(obj['cauchy_derivative_bits'])>=4400
assert set(obj['moments_J'])==set(orig['moments_J'])=={str(k) for k in range(1,121)}
assert obj['moments_J']==orig['moments_J']
B=int(obj['b_scale_bits']); BQ=int(obj['q_scale_bits']); BJ=int(obj['j_scale_bits']); N=100
J={int(k):tuple(map(int,v)) for k,v in obj['moments_J'].items()}
F={int(k):tuple(map(int,v)) for k,v in obj['derivatives_f'].items()}
assert set(F)==set(range(79))
assert all(F[k]==(0,0) for k in range(79) if k%3)
assert all(0<a<=b for a,b in J.values())
# Analytic input |g(z)|<1 on |z|<=1/4 uses precisely these strict
# moment inequalities, a proven complex bound for Phi, and Taylor's formula.
assert all(8*J[q][1] < math.factorial(q-1)*2**BJ for q in range(1,121))
# Rational analytic bounds: |Phi(u)|<180 sum n^4 / 4^n = 7600/9 < 2^12
assert Fr(7600,9)<4096
# Directed rational bounds for the complex theta disc. They imply
# |e^u|<2, |x_n|<6n^2 and Re(x_n)>1.5 n^2 when |u|<=1/8.
def exp_upper(x,n):
    assert 0<=x<Fr(n+2)
    partial=sum((x**k/math.factorial(k) for k in range(n+1)),Fr())
    return partial+(x**(n+1)/math.factorial(n+1))/(1-x/Fr(n+2))
assert exp_upper(Fr(1,8),12)<2
assert exp_upper(Fr(1,2),16)<Fr(5,3)
assert Fr(22,7)*Fr(5,3)<6
assert 3*Fr(3,5)*Fr(7,8)>Fr(3,2)
assert 1-Fr(1,8)+Fr(1,384)-Fr(1,46080)>Fr(7,8) # cos(1/2) lower alternating bound
# e^(3/2) > 4 from first 4 positive terms of its Taylor series
assert sum((Fr(3,2)**k/math.factorial(k) for k in range(4)),Fr())>4
# e^(1/4)<4/3<2 because e^x<=1/(1-x) for 0<=x<1.
assert Fr(4,3)<2
# |g(z)| <= (1/8)e^(1/4) + (2^12)(1/4)^120/120! < 1
assert Fr(1,8)*2 + Fr(2**12,4**120*math.factorial(120))<1
Q=[[int(v) for v in row] for row in obj['q_lower_triangular']]
assert len(Q)==N and all(len(row)==i+1 and row[-1]>0 for i,row in enumerate(Q))
assert len(set(J))==120
# Full signed Hankel H_k(0) intervals, denominated in 2^BJ times a
# positive exact factorial multiplier (not approximating either factorial).
fac119=math.factorial(119)
def origin_h(k):
    if k<120:
        q=120-k
        assert 1<=q<=120
        a,b=J[q]
        fac=fac119//math.factorial(q-1)
        assert fac*math.factorial(q-1)==fac119
    elif k<=198:
        q=k-120
        a,b=F[q]
        if q%2: a,b=-b,-a
        fac=fac119
    elif k==199:
        # (-1)^79 f^(79)(0)=0 by Jacobi evenness (79 is not divisible by 3).
        a,b=0,0
        fac=fac119
    else: raise ValueError(k)
    return a*fac, b*fac

# A(t)=2^100*119!*D H(t) D, D_i=2^(-8i); each A entry is in 2^-B Z.
# Since H'_k(0)=-H_(k+1)(0), NO NEW NONZERO DERIVATIVE IS REQUIRED.

def a_sequence(derivative=False):
    center=[];radius=[]
    for k in range(2*N-1):
        a,b=origin_h(k+int(derivative))
        if derivative: a,b=-b,-a
        shift=B+100-8*k-BJ
        assert shift>=0
        low=a<<shift; high=b<<shift
        assert low<=high
        c=(low+high)//2
        center.append(c)
        radius.append(max(c-low,high-c))
    return center,radius

def congruence_bounds(C,R):
    # all exact, no matrix floating point and no numerical diagonalization
    left=[];left_rad=[]
    for i in range(N):
        qi=Q[i]
        left.append([sum(qi[k]*C[k+j] for k in range(i+1)) for j in range(N)])
        left_rad.append([sum(abs(qi[k])*R[k+j] for k in range(i+1)) for j in range(N)])
    cm=[];rm=[]
    for i in range(N):
        cm.append([sum(left[i][k]*Q[j][k] for k in range(j+1)) for j in range(N)])
        rm.append([sum(left_rad[i][k]*abs(Q[j][k]) for k in range(j+1)) for j in range(N)])
    assert all(cm[i][j]==cm[j][i] and rm[i][j]==rm[j][i] for i in range(N) for j in range(N))
    return cm,rm

print('CASE S03/R t∈[0,h], full theta, alpha=3/2, m=120, r=100, all j<=100',flush=True)
print('METHOD directed input intervals + exact integer congruence + rigorous Taylor remainder',flush=True)
print('SOURCE_CERT_SHA256',hashlib.sha256(raw).hexdigest(),flush=True)
print('SOURCE_MOMENTS_SHA256',hashlib.sha256(src).hexdigest(),flush=True)
print('ALL_120_MOMENTS_POS_LT_1_8 True',flush=True)
print('ANALYTIC Phi(u) EVEN, f(z)=Phi(z^(3/2)) holomorphic |z|<=1/4',flush=True)
print('ANALYTIC_F_DISK_BOUND < 2^12',flush=True)
print('ANALYTIC_G_DISK_BOUND < 1',flush=True)
print('CAUCHY bound |g^(k)(s)| < k! 8^k on 0<=s<=h<=1/8 for 0<=k<=200',flush=True)
print('ORIGIN_DERIVATIVE_LAST k=199 EXACT_ZERO via f^(79)(0)=0',flush=True)

c0,r0=a_sequence(False)
print('CALCULATING_BASELINE_CONGRUENCE',flush=True)
s0,rad0=congruence_bounds(c0,r0)
DEN=1<<(B+2*BQ)
margin0=[(-1)**i*s0[i][i]-rad0[i][i]-sum(abs(s0[i][j])+rad0[i][j] for j in range(N) if j!=i) for i in range(N)]
m0=min(margin0)
assert m0>0
print('SOURCE_ORIGIN_ROW_MARGINS_GT_9_10',10*m0>9*DEN,flush=True)
print('MIN_SOURCE_MARGIN_FLOOR_12_DECIMAL',10**12*m0//DEN,flush=True)
assert 10*m0>9*DEN
print('CALCULATING_EXACT_FIRST_DERIVATIVE_CONGRUENCE',flush=True)
c1,r1=a_sequence(True)
s1,rad1=congruence_bounds(c1,r1)
U1_num=max(sum(abs(s1[i][j])+rad1[i][j] for j in range(N)) for i in range(N))
U1_den=DEN
assert U1_num>0
print('ROW_SUM_OF_FIRST_DERIVATIVE_BOUND_LOG2_CEIL',U1_num.bit_length()-DEN.bit_length()+1,flush=True)
# For s in [0,h], |H_k''(s)| = |g^(k+2)(s)| <= 200!8^200.
# Bound the row norm of QD using its actual dyadic coefficients.
wd=8*(N-1)
row_weighted=[sum(abs(val)<<(8*(N-1-a)) for a,val in enumerate(row)) for row in Q]
weighted_max=max(row_weighted)
weighted_total=sum(row_weighted)
# Q and D give 2^-(BQ+wd) per row; the quadratic Taylor term includes 1/2.
U2_num=(2**100)*fac119 *math.factorial(200)*(8**200)*weighted_max*weighted_total
U2_den=2**(1+2*(BQ+wd))
print('ROW_SUM_OF_SECOND_ORDER_TAYLOR_BOUND_LOG2_CEIL',U2_num.bit_length()-U2_den.bit_length()+1,flush=True)
# E(h) <= h*U1 + h^2*U2. Choose the largest dyadic h<=1/8
# for which E(h) <= half the *actual* certified minimum source margin.
from math import gcd
n=3
while True:
    # exact test: 2*[ U1_num/(U1_den *2^n)+U2_num/(U2_den *2^(2n)) ] <= m0/DEN
    den=U1_den * U2_den * (1<<(2*n))
    loss_num=U1_num*U2_den*(1<<n) + U2_num*U1_den
    assert loss_num>0
    # 2 loss_num / den < m0/DEN
    if 2*loss_num*DEN<m0*den:
        break
    n+=1
    assert n<20000,'unexpectedly no dyadic first cell'
print('SELECTED_DYADIC_CELL [0,2^-%d]'%n,flush=True)
assert n>=3
# The previous dyadic (double interval) does not satisfy the *same* margin-budget test.
if n>3:
    nn=n-1
    den2=U1_den*U2_den*(1<<(2*nn))
    loss_num2=U1_num*U2_den*(1<<nn)+U2_num*U1_den
    assert 2*loss_num2*DEN>=m0*den2
    print('MAXIMAL_DYADIC_UNDER_SELECTED_HALF_MARGIN_BUDGET True',flush=True)
assert 2*loss_num*DEN<m0*den
# Final signed diagonal dominance: baseline margin minus row perturbation
# > m0/2 > 0. For every leading principal block j<=100 off sums only decrease.
remaining_num=m0*den-loss_num*DEN
assert remaining_num>0
assert 2*remaining_num>m0*den
assert loss_num*10**6 < 436293*den
assert remaining_num*10**6 > 563707*den
assert m0*10**6 > 999999*DEN
print('STRICT_ERROR_E_H_LT_0_436293 True',flush=True)
print('STRICT_REMAINING_MARGIN_GT_0_563707 True',flush=True)
print('ROW_PERTURBATION_LT_HALF_ACTUAL_ORIGIN_MARGIN True',flush=True)
print('MIN_SIGNED_ROW_MARGIN_AFTER_PERTURBATION_GT_HALF_SOURCE True',flush=True)
print('ORIGIN_PREFICES 1..100 preserved by SAME lower triangular Q',flush=True)
print('CERTIFIED_ALL_SIGNED_DETERMINANTS_j_1_TO_100_ON_[0,2^-%d] True'%n,flush=True)
print('H_POWER',n,flush=True)
print('T_POSITIVE_BEYOND_THIS_CELL NOT_CERTIFIED',flush=True)
# Exact budget: store K1, K2, m0 as decimal integers/denominators to allow
# an entirely separate verifier to certify inequalities without rerunning matrices.
data={
 'case':'S03/R full theta alpha=3/2 m=120 j<=100 on first positive interval',
 'origin_certificate_sha256':hashlib.sha256(raw).hexdigest(),
 'origin_moments_sha256':hashlib.sha256(src).hexdigest(),
 'n':n,'h_dyadic':'2^-%d'%n,
 'min_origin_margin_num':str(m0),'min_origin_margin_den':str(DEN),
 'first_derivative_row_bound_num':str(U1_num),'first_derivative_row_bound_den':str(U1_den),
 'quadratic_remainder_row_bound_num':str(U2_num),'quadratic_remainder_row_bound_den':str(U2_den),
 'cauchy_bound':'|g^(k)(s)|<=k!*8^k k<=200, s in [0,2^-n]',
 'margin_budget':'E(h)=U1*h+U2*h*h < m0/2',
 'moment_bound':'0<M_q<1/8 q=1..120',
 'g_disk_bound':'|g(z)|<1 for |z|<=1/4'
}
path=D/'first_cell_budget.json'
path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
print('BUDGET_SHA256',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
print('PASS_ALL_j_1_TO_100_FIRST_POSITIVE_CELL',True,flush=True)
