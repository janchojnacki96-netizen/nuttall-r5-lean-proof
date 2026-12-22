#!/usr/bin/env python3
"""Independent exact-rational checks of explicit numerical constants used in README.
Analytic lemmas (Cauchy formula, Gauss exactness, theta identities) are proved
in README; this script checks only the elementary rational inequalities.
"""
from fractions import Fraction as F
from math import factorial

def exp_lower(x,m=40):
    return sum((x**k / factorial(k) for k in range(m)),F(0))

def exp_upper(x,m=40):
    partial=sum((x**k/factorial(k) for k in range(m+1)),F(0))
    first=x**(m+1)/factorial(m+1)
    return partial+first/(1-x/F(m+2))

bounds={
 'e_3/4>2':exp_lower(F(3,4),16)>2,
 'e_2<8':exp_upper(F(2),36)<8,
 'e_2>7':exp_lower(F(2),20)>7,
 'e_3>16':exp_lower(F(3),20)>16,
 'e_31/10>22':exp_lower(F(31,10),20)>22,
 'e_7>1000':exp_lower(F(7),40)>1000,
 'e_8>2000':exp_lower(F(8),40)>2000,
 '2*(22/7)^2<20':2*F(22,7)**2 < 20,
 '20*(1/22+1/1000)<1':20*(F(1,22)+F(1,1000))<1,
 's^(q-1)<2^80':25**119 < 16**119 *2**80,
 '(3/2)^119<2^70':3**119 < 2**(119+70),
 'quad_error_160_panels_112nodes<2^-575':4*2**90*F(1,8)**224 < F(1,2**575),
 'all_real_theta_terms_n>=16<2^-1000':40*2**1000*3**768<8**768,
 'far_tail<2^-1900':2**(1900+74)*3**1500<8**1500,
 'legendre_gauss_radius_const':2*F(3,2)/(1-F(1,8))<4,
 'complex_phi_prefactor<2^9':8*64<=2**9,
 'complex_u_im_bound':4*F(15,128)<F(1,2),
 'cos(1/2)>1/2':1-F(1,2)**2/2>F(1,2),
 'u(3/2)<2':F(3,2)**3 < 4,
 'x(s>=3/2,n)>=3000 n²':3*exp_lower(F(7),40)>3000,
 'far_tail_logarithmic_derivative<-1':F(119,F(3,2)) + (13-4*3000)< -1,
}
for name,ans in bounds.items():
    print('EXACT_RATIONAL_BOUND',name,'PASS' if ans else 'FAIL')
    assert ans,name
print('ALL_NUMERIC_BOUND_CONSTANTS_VALIDATED',len(bounds))
