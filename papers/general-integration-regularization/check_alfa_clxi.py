"""Phase mesh in CLXI and Taylor jets of CLXII."""
from fractions import Fraction as Q
from math import factorial
from sympy import symbols, Matrix, Rational, expand
# Q bounds for P*k_c = pi/2 - 1
d=Q(57,100)
assert sorted((5*i)%11 for i in range(11))==list(range(11))
assert d*5/2>1 and 1/(100*d)<Q(1,20)
assert Q(81,100)**2<1
t=symbols('t')
for r in range(1,6):
    m=2*r+7
    a={j:(j*j+7*j+2)%31 for j in range(1,m+1)}
    # polynomial with the prescribed jet at zero
    P=sum((-1)**j*Rational(a[m-j],factorial(j))*t**j for j in range(m))
    H=Matrix(r,r,lambda i,l:P.diff(t,i+l))
    B=Matrix(r,r,lambda i,l:sum((-1)**j*Rational(a[m-i-l-j],factorial(j))*t**j for j in range(6)))
    diff=expand(H.det(method='berkowitz')-B.det(method='berkowitz'))
    assert all(diff.coeff(t,i)==0 for i in range(6))
print('PASS phase mesh, margins and 30 Taylor coefficients')
