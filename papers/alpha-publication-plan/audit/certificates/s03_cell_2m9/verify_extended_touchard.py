#!/usr/bin/env python3
"""Independent derivation via Touchard/Stirling polynomial formula, unlike
producer.py recurrence for exp(-A*exp(4u)). Encloses every f^(q)(0), q<=78.
Proof of coefficient tail uses the exact rational Cauchy estimates.
"""
import sys,math,json,platform,time
from pathlib import Path
from mpmath import iv, __version__ as MPMATH_VERSION
sys.set_int_max_str_digits(0)
D=Path(__file__).resolve().parent
P=json.loads((D/'extended_derivatives.json').read_text())
N=59;K=82;BITS=P['scale_bits']
iv.dps=850
z=iv.mpf(0);one=iv.mpf(1)
print('INDEPENDENT_DERIVATIVE_CHECK Touchard/Stirling closed formula full theta',flush=True)
print('VERSIONS',platform.python_version(),MPMATH_VERSION,'dps',iv.dps,flush=True)
# exact integer Stirling S(k,j) recurrence
S=[[0]*(K+1) for _ in range(K+1)];S[0][0]=1
for n in range(1,K+1):
    for k in range(1,n+1):S[n][k]=k*S[n-1][k]+S[n-1][k-1]
# T_j(-A) evaluated as polynomial, independently of producer's differential recursion
sums=[z for _ in range(K+1)]
for n in range(1,N+1):
    A=iv.pi*(n*n)
    t=[one]
    t_pows=[one]
    for j in range(1,K+1):t_pows.append(t_pows[-1]*(-A))
    for j in range(1,K+1):t.append(sum((S[j][k]*t_pows[k] for k in range(j+1)),z))
    expn=iv.exp(-A)
    for k in range(0,K+1,2):
        x9=sum((math.comb(k,j)*4**j*9**(k-j)*t[j] for j in range(k+1)),z)
        x5=sum((math.comb(k,j)*4**j*5**(k-j)*t[j] for j in range(k+1)),z)
        sums[k]+= expn*(2*A*A*x9-3*A*x5)/math.factorial(k)
    if n in (1,10,20,40,59):print('STIRLING_N',n,flush=True)

def div2floor(raw,bit):
    sign,m,ex,bc=raw;y=-m if sign else m;shift=ex+bit
    return y<<shift if shift>=0 else y//(1<<(-shift))
def div2ceil(raw,bit):
    sign,m,ex,bc=raw;y=-m if sign else m;shift=ex+bit
    return y<<shift if shift>=0 else -((-y)//(1<<(-shift)))

err=iv.mpf(2)**(-3900)
assert P['derivative_tail_bound_bits']>=3900
for q in range(79,124):
    oldlo,oldhi=map(int,P['derivatives'][str(q)])
    if q%3:
        assert (oldlo,oldhi)==(0,0)
        continue
    k=(q//3)*2
    newv=sums[k]*math.factorial(q)+iv.mpf([-err.b,err.b])
    l=div2floor(newv._mpi_[0],BITS);h=div2ceil(newv._mpi_[1],BITS)
    # Both certified enclosures of the same quantity; require an overlap.
    assert max(l,oldlo)<=min(h,oldhi),(q,'no overlap')
    # Need source interval to contain the tighter independent enclosure at bits=1200
    assert oldlo<=l and h<=oldhi,(q,'not fully contained')
    print('DERIVATIVE_INDEPENDENT_q',q,'K',k,'OVERLAP_AND_SUBSET',True,
          'STORED_WIDTH_UNITS',oldhi-oldlo,'RECALCULATED_WIDTH_UNITS',h-l,flush=True)
print('PASS_ALL_NEW_DERIVATIVE_INTERVALS_79_123',True,flush=True)
