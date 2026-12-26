"""Exact finite checks of Lambda V, including nonconstant complex curvature."""
from sympy import I, Rational, symbols, diff, cancel, Matrix, factorial, expand
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run without -O")

u = symbols("u")
for j in range(1, 120):
    for k in range(2, 32):
        assert k*(k-1)*sum((j-i)*i**(k-1) for i in range(1,j)) <= j**(k+1)
        d = 2*(k-1)
        assert d*(d+1+Fraction(7,10)) <= 4*k*(k-1)
for k in range(1, 15):
    def derivative(f):
        return (u-1)*diff(f,u)/2
    assert cancel(derivative(derivative(u**k)) - (1-u)**2/4*(
        diff(u**k,u,2)-diff(u**k,u)/(1-u))) == 0
print("OK: majorant sums, derivative factors and change of variable")

# Work in Taylor series at 0, with exact complex coefficients.
N=14
def div(p,q):
    assert q[0] != 0
    res=[]
    for k in range(min(len(p),len(q))):
        res.append(cancel((p[k]-sum(res[i]*q[k-i] for i in range(k)))/q[0]))
    return res
def D(p):
    return [(k+1)*v for k,v in enumerate(p[1:])]
def H(p):
    return [-a for a in D(div(D(p),p))]
for t in (1,1+I):
    g=[(t**k+3*(-2)**k+5*4**k+7*(-5)**k+9*7**k+11*8**k+13*(-8)**k)/factorial(k) for k in range(N+1)]
    hs=[]
    for j in range(1,8):
        W=(-1)**(j*(j-1)//2)*Matrix(j,j,lambda i,k: factorial(i+k)*g[i+k]).det()
        P=g[0]**j
        for i,hi in enumerate(hs,1):
            P *= (i*hi[0])**(j-i)
        assert expand(P-W) == 0
        if j==7:
            break
        terms=[H(hi) for hi in hs]
        hs.append([expand(H0+sum((j-i)*v[k] for i,v in enumerate(terms,1))/Rational(j))
                   for k,H0 in enumerate(H(g)[:N-2*j+1])])
print("OK: Toda product vs direct determinants, orders 1..7")
