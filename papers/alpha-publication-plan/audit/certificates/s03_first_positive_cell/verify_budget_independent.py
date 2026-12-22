#!/usr/bin/env python3
"""Independent exact budget checker. No mpmath, matrix LDL or producer import.

This second checker validates SHA-256 provenance, derived weighted QD norms
and the final dyadic inequality using only integers and rational arithmetic.
The main verify_first_cell.py independently computes K1 from directed matrices.
"""
import json, hashlib, math
from fractions import Fraction as F
from pathlib import Path
D=Path(__file__).resolve().parent
b=json.loads((D/'first_cell_budget.json').read_text())
o=json.loads((D/'certificate.json').read_text())
src=(D/'moments_1_120.json').read_bytes()
assert hashlib.sha256((D/'certificate.json').read_bytes()).hexdigest()==b['origin_certificate_sha256']
assert hashlib.sha256(src).hexdigest()==b['origin_moments_sha256']
assert o['moment_source_sha256']==b['origin_moments_sha256']
assert o['N']==100 and o['q_scale_bits']==1200
Q=[[int(v) for v in x] for x in o['q_lower_triangular']]
N=100
wd=8*(N-1)
rn=[sum(abs(val)<<(8*(N-1-a)) for a,val in enumerate(row)) for row in Q]
assert len(rn)==100
bound2_from_Q=F(2**100*math.factorial(119)*math.factorial(200)*8**200*max(rn)*sum(rn),2**(1+2*(o['q_scale_bits']+wd)))
bound2_input=F(int(b['quadratic_remainder_row_bound_num']),int(b['quadratic_remainder_row_bound_den']))
assert bound2_input==bound2_from_Q
base=F(int(b['min_origin_margin_num']),int(b['min_origin_margin_den']))
first=F(int(b['first_derivative_row_bound_num']),int(b['first_derivative_row_bound_den']))
assert base>F(9,10) and first>0
n=int(b['n']); assert 3<=n<20000
h=F(1,2**n)
E=first*h+bound2_input*h*h
assert E<base/2
assert E<F(436293,10**6)
assert base-E>F(563707,10**6)
if n>3: assert first*(2*h)+bound2_input*(4*h*h)>=base/2
print('SOURCE_SHA256_OK True')
print('WEIGHTED_QD_NORMS_RECOMPUTED True')
print('QUADRATIC_TAYLOR_CONST_RECOMPUTED True')
print('EXACT_HALF_MARGIN_TEST True')
print('EXACT_E_LT_436293_OVER_1E6 True')
print('EXACT_FINAL_MARGIN_GT_563707_OVER_1E6 True')
print('DOUBLE_H_FAILS_SAME_HALF_MARGIN_BUDGET True')
print('CERTIFIED_H 2^-%d'%n)
print('INDEPENDENT_BUDGET_VERIFICATION PASS')
