#!/usr/bin/env python3
"""Independent exact-integer endpoint validator for S03/R t=0, ranks <=40.

Only Python's standard library. The producer's interval integration must be
re-run separately to establish provenance of moment enclosures; this checker
validates the determinant signs *conditional on* those intervals.
"""
import hashlib,json,math,sys
from pathlib import Path
D=Path(__file__).resolve().parent
P=D/'certificate.json'
sys.set_int_max_str_digits(0)
a=json.loads(P.read_text())
n=a['n'];JB=a['j_scale_bits'];BB=a['b_scale_bits'];QB=a['q_scale_bits']
assert 13<=n<=40 and JB==1040 and BB==JB-100+8*(2*n-2)
assert a['max_q']==120 and a['min_q']==120-2*(n-1)
assert a['gauss_order']>=112 and a['analytic_gauss_err_bits']==575
assert a['analytic_theta_tail_bits']==1000 and a['analytic_far_err_bits']==1900
mom={int(k):(int(x),int(y)) for k,(x,y) in a['moments_J'].items()}
assert set(mom)==set(range(a['min_q'],121))
assert all(0<lo<=hi for lo,hi in mom.values())
Q=[[int(x) for x in row] for row in a['q_lower_triangular']]
assert len(Q)==n and all(len(row)==i+1 and row[-1]>0 for i,row in enumerate(Q))
print('DATA_SHA256',hashlib.sha256(P.read_bytes()).hexdigest())
print('EXACT_INTEGER_VALIDATION_ONLY no floating-point arithmetic')
print('MOMENT_COUNT',len(mom),'Q_RANGE',min(mom),max(mom))
print('CONGRUENCE_ROWS',n,'SCALE_BITS',BB+2*QB)
print('TRIANGULAR_Q_POSITIVE_DIAGONAL',True)

# B =2^100 119! diag(2^-8i) H diag(2^-8i), H_ij=J_(120-i-j)/(119-i-j)!.
# l,u represent 2^BB B_(ij), with exact integer inclusions.
lo=[];hi=[]
for k in range(2*n-1):
    q=120-k
    f=math.factorial(119)//math.factorial(q-1)
    assert f*math.factorial(q-1)==math.factorial(119)
    t=BB+100-8*k-JB
    assert t>=0
    l,u=mom[q]
    lo.append((l*f)<<t);hi.append((u*f)<<t)
cent=[(l+u)//2 for l,u in zip(lo,hi)]
rad=[max(c-l,u-c) for l,u,c in zip(lo,hi,cent)]

# Matrix entries S = Q B Q^T, Q integers/2^QB, 2^(BB+2QB) S_ij lies in [C_ij - R_ij,C_ij+R_ij].
C=[[0]*n for _ in range(n)];R=[[0]*n for _ in range(n)]
for i in range(n):
    for j in range(i+1):
        c=r=0
        for k,x in enumerate(Q[i]):
            for m,y in enumerate(Q[j]):
                c+=x*y*cent[k+m]
                r+=abs(x*y)*rad[k+m]
        C[i][j]=C[j][i]=c
        R[i][j]=R[j][i]=r
    if i%10==9:print('EXACT_CONGRUENCE_ROWS_ASSEMBLED',i+1,flush=True)
DEN=1<<(BB+2*QB)

# Each prefix j is assessed on *its own* j rows and columns; if full-rank
# dominance fails it does not retroactively revoke a smaller prefix.
first_unresolved=None
for j in range(1,n+1):
    mrows=[]
    for i in range(j):
        margin=(-1)**i*C[i][i]-R[i][i]-sum(abs(C[i][k])+R[i][k] for k in range(j) if k!=i)
        mrows.append(margin)
    good=all(x>0 for x in mrows)
    margin=min(mrows)
    strong=10*margin>9*DEN
    floor=margin*10**12//DEN
    print('PREFIX',j,'SIGNED_SIGMA',(-1)**(j*(j-1)//2),'DOMINANCE',good,'MIN_MARGIN_GT_9_10',strong,
          'MIN_MARGIN_FLOOR_1E-12',f'{floor//10**12}.{floor%10**12:012d}',flush=(j>=13 or j in (1,12)))
    if j>=13 and not good and first_unresolved is None:first_unresolved=j
    if j>=13 and good:assert strong,(j,'positive but unexpected small margin')
    if j>=13 and (first_unresolved is None):
        print('CERTIFIED_SIGNED_RANK',j,'STRICTLY_POSITIVE True',flush=True)

if first_unresolved is None:
    full_margins=[(-1)**i*C[i][i]-R[i][i]-sum(abs(C[i][k])+R[i][k] for k in range(n) if k!=i) for i in range(n)]
    loss=max(0,DEN-min(full_margins))
    radmax=max(R[i][j] for i in range(n) for j in range(n))
    offmax=max(abs(C[i][j])+R[i][j] for i in range(n) for j in range(n) if i!=j)
    # The integer bit_length creates a strict power-of-two UPPER bound.
    print('FULL_MATRIX_MARGIN_LOSS_LT_2_POW',loss.bit_length()-(BB+2*QB))
    print('MAX_CONGRUENCE_INTERVAL_RADIUS_LT_2_POW',radmax.bit_length()-(BB+2*QB))
    print('MAX_OFFDIAGONAL_ENCLOSURE_LT_2_POW',offmax.bit_length()-(BB+2*QB))
    print('PASS_ALL_RANKS_13_THROUGH',n,'t=0 full theta True')
else:
    print('FIRST_UNRESOLVED_RANK',first_unresolved)
print('VALIDATION_NOTE moment-integral-enclosures require producer, not proved by verifier alone')
sys.exit(0 if first_unresolved is None else 2)
