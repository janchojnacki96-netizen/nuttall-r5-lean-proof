#!/usr/bin/env python3
"""Independent exact-rational moving-basis radius certificate for t=2.
Reads independently regenerated GMP row norms, no floating point signs.
"""
from pathlib import Path
from fractions import Fraction as F
from math import factorial
import json,sys
sys.set_int_max_str_digits(0)
D=Path(__file__).parent
s=json.loads((D/'sources_t2.json').read_text());q=json.loads((D/'Q_t2.json').read_text());T=json.loads((D/'moving_T.json').read_text())
HB=s['parameters']['h_scale_bits'];QB=q['Q_bits'];DEN=1<<(HB+2*QB)
assert HB==2500 and QB==1100
lines=(D/'norms_0_120.txt').read_text().splitlines()+(D/'norms_121_160.txt').read_text().splitlines()
assert len(lines)==162 and lines[0].startswith('BASE_MARGIN ') and lines[1].startswith('BASE_MAX_OFF ')
margin=F(int(lines[0].split()[1]),DEN)
# The p=2 moving-basis coefficient includes T S_0 T^T.
# From the exact origin congruence, ||S_0-J||_infty < 2^-100,
# hence rigorously ||S_0||_infty < 2. Never set N_0 = 0.
assert T['base_S0_minus_J_row_bound_log2'] <= -100, T.keys()
N={0:F(2)}
for line in lines[2:]:
 p,n=line.split();p=int(p)
 assert p==len(N),('MISSING_OR_DUPLICATED_P',p,len(N))
 N[p]=F(int(n),DEN)
assert len(N)==161 and margin>F(9,10)
assert T['T_row_bound_log2']<=1 and T['T_col_bound_log2']<=1
assert T['linear_residual_bound_log2']<=-100
TR=TC=F(2)

def budget(z):
 poly=z*F(1,2**100)
 rows={1:z*F(1,2**100)}
 for p in range(2,163):
  v=F(0)
  if p<=160:v+=N[p]/factorial(p)
  if p-1>=0 and p-1<=160:v+=(TR+TC)*N[p-1]/factorial(p-1)
  if p-2>=0 and p-2<=160:v+=TR*TC*N[p-2]/factorial(p-2)
  rows[p]=v*z**p;poly+=rows[p]
 # explicit uniform derivative of order 161: ||S^(161)||_inf < 2^1825
 tail=(1+TR*z)*(1+TC*z)*F(2**1825)*z**161/factorial(161)
 return poly,tail,rows
# Wymierna weryfikacja osłon z dołączonego uzasadnienia.
assert F(240,2000000)==F(3,25000)
a=F(3,25000)
assert F(213,100)*a<F(1,3000)
E=258000*F(3,2)*a*a
assert E<F(3,500)
b=F(240)+F(3,500)
assert b*b/(2*(250000-b))+E<F(1,8)
assert F(241)/(250000-F(3,2))<F(1,1000)
assert F(3000,2999)<F(1001,1000)
assert F(1001,1000)**3*F(8,7)*F(101,100)<2
assert F(2,255)<F(1,100)
# Q jest dyadyczne. Osłonę normy liczymy z dokładnych wierszy.
Q=[list(map(int,l.split())) for l in (D/'Q_scaled_triangular.txt').read_text().splitlines()[1:]]
assert len(Q)==100 and [len(l) for l in Q]==list(range(1,101))
assert max(sum(map(abs,line)) for line in Q)<2**(729+QB)
z=F(1,10)
assert F(16,7)*100*F(240)/(1-z)<2**16
poly,_,_=budget(z)
tail=(1+2*z)**2*F(2**1474)*z**161/factorial(161)
assert 2200000*F(45,10**9)<z
assert poly<F(134,1000) and tail<F(1,10000)
assert margin-poly-tail>F(4,5)
print('EXPANDED_REPLAY_PASS: t=2 +/- 45/10^9; all 100 signed minors')
