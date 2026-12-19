#!/usr/bin/env python3
"""Pure-integer independent validation of the S03/R t=0 j=6..12 data.

Checks interval congruence and signed strict diagonal dominance.  It
validates the determinant signs *given* the certified interval moments in
s03_t0_j6_j12_data.json; regenerating/inclusion-proving moment data requires
running s03_t0_j6_j12_rigorous.py (Gauss + analytic remainder bounds).
No mpmath needed for this checker.
"""
import hashlib
import json
from math import factorial
from pathlib import Path
D=Path(__file__).resolve().parent
P=D/'s03_t0_j6_j12_data.json'
a=json.loads(P.read_text())
assert a['n']==12 and a['j_scale_bits']==384 and a['b_scale_bits']==460 and a['q_scale_bits']==224
assert a['gauss_order']==48 and a['panels']==72
N=a['n'];J_BITS=a['j_scale_bits'];B_BITS=a['b_scale_bits'];Q_BITS=a['q_scale_bits']
J={int(k):(int(x[0]),int(x[1])) for k,x in a['moments_J_98_to_120'].items()}
assert set(J)==set(range(98,121))
assert all(0<lo<=hi for lo,hi in J.values())
Q=[[int(x) for x in row] for row in a['q_lower_triangular']]
assert len(Q)==N and all(len(row)==i+1 and row[-1]>0 for i,row in enumerate(Q))
# Algebraically exact dyadic interval matrix for 2^100 119! D H D
# with D=diag(2^(-8i)) and H_ij=J_{120-i-j}/(119-i-j)!.
lows=[];highs=[]
for k in range(2*N-1):
    q=120-k
    f=factorial(119)//factorial(q-1)
    assert f*factorial(q-1)==factorial(119)
    multiplier=f<<(176-8*k)
    lows.append(J[q][0]*multiplier)
    highs.append(J[q][1]*multiplier)
centers=[(lo+hi)//2 for lo,hi in zip(lows,highs)]
radius=[max(c-lo,hi-c) for lo,hi,c in zip(lows,highs,centers)]
C=[];R=[]
for i in range(N):
    row_c=[];row_r=[]
    for j in range(N):
        c=r=0
        for k,x in enumerate(Q[i]):
            for l,y in enumerate(Q[j]):
                c+=x*y*centers[k+l]
                r+=abs(x*y)*radius[k+l]
        row_c.append(c)
        row_r.append(r)
    C.append(row_c);R.append(row_r)
DEN=1<<(B_BITS+2*Q_BITS)
assert C==[list(x) for x in zip(*C)],'bad symmetric center'
assert R==[list(x) for x in zip(*R)],'bad symmetric radius'
print('DATA_SHA256',hashlib.sha256(P.read_bytes()).hexdigest())
print('EXACT_INTEGER_END_VALIDATION',True)
print('MOMENT_RANGE',min(J),max(J),'COUNT',len(J))
print('CONGRUENCE_ROWS',N,'SCALE_BITS',B_BITS+2*Q_BITS)
min_margin=None
for i in range(N):
    s=(-1)**i
    diag=s*C[i][i]
    total_error=R[i][i]+sum(abs(C[i][j])+R[i][j] for j in range(N) if i!=j)
    margin=diag-total_error
    if min_margin is None or margin<min_margin:min_margin=margin
    # Display an exact rational *floor* in 10^-12 units, not an mp estimate.
    dec_floor=margin*10**12//DEN
    print('ROW',i+1,'SIGN',s,'DIAG_SIGNED_GT_ZERO',diag>0,
          'EXACT_FULL_ROW_MARGIN_POSITIVE',margin>0,
          'EXACT_FULL_ROW_MARGIN_GT_9_10',10*margin>9*DEN,
          'MARGIN_LOWER_FLOOR_1E-12',f'{dec_floor//10**12}.{dec_floor%10**12:012d}')
    assert margin>0,(i+1,'first unresolved row')
    assert 10*margin>9*DEN,(i+1,'strong margin failed')
for j in range(6,N+1):
    # Any prefix Q_j is lower triangular invertible; any prefix of
    # S=QAQ^T is signed diagonally dominant, and by deformation it has
    # determinant sign product((-1)^i).  det(A_j) same sign as det(S_j).
    sigma=(-1)**(j*(j-1)//2)
    print('CERTIFIED_ORIGIN_j',j,'SIGMA',sigma,'SIGNED_DET_POSITIVE',True)
print('MIN_SIGNED_ROW_MARGIN_GT_9_10',10*min_margin>9*DEN)
print('PASS_ONLY_j_6_TO_12_t0',True)
