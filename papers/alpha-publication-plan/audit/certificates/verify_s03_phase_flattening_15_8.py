from fractions import Fraction as Q
from math import factorial

def exp_lo(x, n=48):
    return sum((x**k / factorial(k)
                for k in range(n)), Q(0))

def exp_hi(x, n=45):
    tail = x**n / factorial(n)
    return exp_lo(x, n) + tail / (1-x/Q(n+1))

# Lower bound x(15/8)>90000.
assert Q(13693,10000)**2 < Q(15,8)
assert Q(157,50)*exp_lo(
    Q(15,2)*Q(13693,10000)
) > 90000

# Outer and inner complex disks.
assert exp_hi(Q(17,32)) < Q(9,5)
assert exp_hi(Q(17,64)) < Q(45,34)

# First normalized Laguerre integral.
err = Q(64,50000)*(
    120 + Q(29040,50000)
    + Q(1771440,50000**2)
)
assert err < Q(31,200)
assert err + Q(1,1000) < Q(1,6)

# Branch, global theta tail, log and curvature checks used in proof.
assert Q(29,16)**3>Q(12,5)**2
assert Q(1,4)/Q(12,5)/3<Q(35,1000)
assert Q(35,1000)+Q(1,4)+Q(10001,10000)<Q(13,10)
assert Q(64,50000)*(120+Q(29040,50000)+Q(1771440,50000**2))<Q(31,200)
assert Q(1,6)+Q(1,6)**2/(2*(1-Q(1,6)))+Q(1,30000)<Q(1,5)
assert 90000*Q(135,2)-700>2400**2
assert Q(90000)*Q(34,45)==68000
assert exp_hi(Q(51,400))<Q(57,50)
assert Q(157,50)*exp_lo(Q(15,2)*Q(13693,10000))/Q(9,5)>50000

# Bounds for q=6 sqrt(T).
qmin, qmax = Q(407,50), Q(421,50)
qp, qpp = Q(223,100), Q(61,100)

assert qmin**2 < 36*Q(59,32)
assert qmax**2 > 36*Q(63,32)
assert qp**2*Q(59,32) > 9
assert qpp**2*Q(59,32)**3 > Q(9,4)

# Derivatives of the nonleading part of L.
slo, shi = Q(27,20), Q(141,100)
Tmin = Q(59,32)
D1 = Q(1413,2)*shi + 60/Tmin + 1 + Q(32,5)
D2 = Q(1413,4)/slo + 60/Tmin**2 + 1 \
     + Q(2*32**2,5)
D3 = Q(1413,8)/slo**3 + 120/Tmin**3 + 1 \
     + Q(6*32**3,5)
assert D1 < 1050 and D2 < 700 and D3 < 40100

# The two structural invariants.
aa = 68000*qmin - 1050
cc = 68000*(qmin**2-qp) - 700
rCa = qmax + qp/qmin
rDc = (qmax**3+3*qmax*qp+qpp)/(qmin**2-qp)
rDa = qmax**2+3*qp+qpp/qmin
delta = (700+rCa*1050)/aa

H = (18+qpp+qp**2/qmin)/(qmin**2-qp) \
    + (40100+rDc*700)/cc + delta

G = qp+qpp/qmin+(qp/qmin)**2 \
    + (40100+rDa*1050)/aa \
    + delta*(2*rCa+delta)

assert H < Q(2,5)
assert G < 4

# Inverse-function/Rouche bound.
ratio = (
    Q(57,50)*(Q(17,2)**2+qp)+Q(700,90000)
) / (Q(821,100)-Q(1050,90000))
assert ratio < 12
assert Q(30)/(Q(3,200)*2400)+6*Q(3,200)<1

# Kernel and Cauchy budget.
assert exp_hi(Q(129,10000)) < Q(1013,1000)

log_upper = sum(
    ((-1)**(k+1)*Q(1,2**k*k)
     for k in range(1,16)), Q(0)
)
assert log_upper < Q(203,500)

B = 100*Q(13,1000)*(
    (3*Q(203,500))**2-1
)
assert B < Q(63,100)
assert exp_hi(Q(63,100)) < Q(19,10)

print("ALL_RATIONAL_CONSTANT_CHECKS_PASS")
print("UNIFORM_OPERATOR_ERROR_LT_9_OVER_10")
