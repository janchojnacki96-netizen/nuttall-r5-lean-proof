#!/usr/bin/env python3
"""Rational arithmetic checks accompanying S03 rank-four analytic audit."""
from fractions import Fraction as F
from math import factorial

def exp_bounds(y, n=120):
    assert 0 <= y < n+2
    term = s = F(1)
    for k in range(1, n+1):
        term *= y/k
        s += term
    q = term*y/(n+1)
    return s, s+q/(1-y/(n+2))

def atan_bounds(z):
    s = sum(((-1)**k*z**(2*k+1)/(2*k+1) for k in range(14)), F(0))
    return s, s+z**29/29

p0,p1=atan_bounds(F(1,5))
q0,q1=atan_bounds(F(1,239))
pi_lo,pi_hi=16*p0-4*q1,16*p1-4*q0 # Machin
assert F("3.14159") < pi_lo < pi_hi < F("3.14160")
assert F("1.41421")**2<2
assert F("1.63936")**2>F(43,16)
assert pi_lo*exp_bounds(8*F("1.41421"))[0]>250000
assert pi_hi*exp_bounds(F(43,4)*F("1.63936"))[1]<150000000

d=F(1,250000)
assert 1+F(260,2000000)/2 < F("1.00004")**2
assert exp_bounds(F(260,250000)*F("1.00004"))[1]<F("1.0011")
assert F("1.0011")*F("1.00004")**2*F("1.03")<F("1.032")
assert F("1.0011")*F("1.00004")**3*(1+3*F(".030"))<F("1.10")
assert F("1.0011")*F("1.00004")**4*(1+6*F(".030")+3*F(".030")**3)<F("1.19")
assert exp_bounds(F(".26"))[1] < F("1.3")
assert 9*F(3,4)/(36*F("1.41421")**3) < F(".068")
# Local correction (use deliberately loose bounds on the explicit ninth-power term).
for j,base,target in [(2,F(1032,1000),F("1.04")),
                      (3,F("1.10"),F("1.12")),
                      (4,F("1.19"),F("1.25"))]:
    assert base+F(".1")*d+2*factorial(j)*4**j*d*d < target
assert F("1.018")-F(".1")*d-2*factorial(2)*4**2*d*d>F("1.01")
M=F("272.66")
assert F("1.01")-d*M*M>F(".70")
assert 3*F("1.01")**2-d*(6*F("1.04")*M*M+4*F("1.12")*M+F("1.25"))>F("1.19")
assert 1-F("1.04")*d*260**2/2 > F(".85") # sufficient for local expectation
assert exp_bounds(F(".141"))[1]*F(".86")<1
assert F("1.001")>exp_bounds(F(81,32)*d+F(3,2*250000-3))[1]

# e > 2.718 from its positive power series; Chernoff rate at 260.
assert sum((F(1,factorial(k)) for k in range(8)), F(0))>F("2.718")
prob=F(13,6)**120/F("2.718")**140
assert prob < F("4e-21")
for j,tol in [(2,F("3.3e-20")),(4,F("1.3e-19"))]:
    assert (2**j-1+F("1.001")*2**j)*prob+F("1e-100") < tol
assert 20*16 < 2**9 and F("2.718")**250 > 2**9 * 10**100

a=F("3.3e-20"); c=F("1.3e-19"); Q=F(".85"); d_min=F(1,150000000)
assert F(".70")*d_min*Q-a>F("3.9e-9")
assert (F("1.19")-F("1.04")**2)*d_min**2*Q-c-2*F("1.04")*d*a-a*a/Q>F("3.9e-18")

# Rank 4: repeat the local budget on 0 <= y <= 400.
from math import comb
assert 6*F("1.41421")*250000*F(".00019") > 400
assert 1+F(".00019")/2<F("1.0001")**2
assert exp_bounds(F(400,250000)*F("1.0001"))[1]<F("1.00161")
# E^(j)(y)/delta^j: elementary falling factorial, t>=2, s>=t.
a_max=F(1,24)/F("1.41421")
a_floor=F(1,12)/(F("2.688")*F("1.64"))
assert a_floor>F(".018") and a_max<F(".030")
assert a_max**2<F(".0009") and 3*a_max**3<F(".00008")
assert 15*a_max**4<F(".000012") and 105*a_max**5<F(".000003")
# Upper bounds for derivatives of exp(E) from complete Bell polynomials.
def bell(r):
    b=[F(1)]
    for n in range(len(r)):
        b.append(sum(comb(n,k)*b[n-k]*r[k] for k in range(n+1)))
    return b
r=list(map(F,["1.0001",".030",".0009",".00008",".000012",".000003"]))
b4=bell(r)
for j,cap in enumerate(map(F,["1.04","1.12","1.21","1.35","1.54"]),2):
    # 9/4 E and log(1-3/(2X)) (Cauchy on the same radius 1/4).
    ub=F("1.00161")*b4[j]+F(9,4)*r[j-1]*d+2*factorial(j)*4**j*d*d
    assert ub<cap, (j, float(ub), float(cap))
assert 1+F(".018")-F(9,4)*r[1]*d-2*factorial(2)*4**2*d*d>F("1.015")
assert F(9,4)+F(3,2*250000-3)<F("2.26")
assert exp_bounds(F(".26"))[1]<F("1.3")

assert sum((F(1,factorial(k)) for k in range(12)), F(0))>F("2.71828")
p400=F(10,3)**120/F("2.71828")**280
assert p400 < F("1.4e-59")
Q_min=F(".9697")
assert 1-p400-F(".52")*d*120*121>Q_min
assert F("1.001")/Q_min<F("1.033")
def Gmoment(j):
    m=F(1)
    for k in range(j): m*=120+k
    return m
def Hmoment(n):
    return sum(comb(n,k)*F("2.26")**(n-k)*F("1.04")**k*Gmoment(k) for k in range(n+1))
M={k:F(z) for k,z in [(1,"132"),(2,"16820"),(3,"2.18e6"),(4,"2.83e8"),(6,"4.90e12")]}
for k, bound in M.items():
    assert F("1.033")*Hmoment(k)<bound
lo,hi=F("1.015"),F("1.04")
b3,b_4,b5,b6=map(F,["1.12","1.21","1.35","1.54"])
u=lo-d*M[2]
v_err=d*(4*b3*M[1]+b_4)
v_lo=3*lo**2-6*d*hi*M[2]-v_err
v_hi=3*hi**2+d*d*M[4]+v_err
z_lo=15*lo**3-45*d*hi**2*M[2]-d**3*M[6]-20*b3*d*d*M[3]-60*hi*b3*d*M[1]-10*b3**2*d-15*b_4*d*d*M[2]-15*hi*b_4*d-6*b5*d*d*M[1]-b6*d*d
assert u>F(".9477")
# The arithmetic gives 2.66845...; tail-normalized terms remain strictly ordered.
assert v_lo>F("2.668") and v_hi<F("3.252")
assert z_lo>F("12.37")
# Bound |W^(j)(400)| for boundary terms. Cauchy is only used for log(1-3/(2X)).
bvals=[d*(F("2.26")+400*hi),hi*d,b3*d*d,b_4*d**3,b5*d**4]
assert max(bell(bvals))*F("1.001")<2
err=200*p400+F("1e-100")
assert err<Q_min*d_min**3*F("1e-30")
tiny=F("1e-30")
assert (u-tiny)*(z_lo-tiny)-(v_hi+tiny)**2>F("1.1")
assert (1-tiny)*(v_lo-tiny)-(hi+tiny)**2>F("1.5")
assert F("1.5")*F("1.1")*Q_min**4>1

# Rank five: independent rational reconstruction with relaxed derivative caps.
from itertools import product
cap = list(map(F, ["1.0001",".030",".0009",".00008",".000012",
                   ".000003",".0000007",".00000023"]))
for j in range(2,9):
    assert factorial(2*j-4)//(2**(j-2)*factorial(j-2)) * a_max**(j-1) < cap[j-1] if j>=3 else a_max<cap[1]
for j,B in enumerate(bell(cap)[1:],1):
    if j>=3:
        assert F("1.00161")*B + F(9,4)*cap[j-1]*d + 4*factorial(j)*4**j*d*d < F("2.3")
assert F("1.00161") * bell(cap)[2]+F(9,4)*cap[1]*d + 4*factorial(2)*4**2*d*d < F("1.04")
assert 1+F(".018")-F(9,4)*cap[1]*d-4*factorial(2)*4**2*d*d>F("1.015")
assert exp_bounds(F(".26"))[1]<F("1.3")
assert F("1.001")/F(".969")<F("1.034")
assert F(9,4)+F(3,2*250000-3) < F("2.3")

def hm(n):
    return F("1.034")*sum(comb(n,k)*F("2.3")**(n-k)*F("1.04")**k*Gmoment(k) for k in range(n+1))
def parts(n,j=1):
    if n==0:
        yield [0]*(9-j)
    elif j<=8:
        for a in range(n//j+1):
            for p in parts(n-a*j,j+1):
                yield [a]+p
def brem(k):
    total=F(0)
    for m in parts(2*k):
        if not sum(m[2:]):
            continue
        e=m[0]+m[1]+sum(j*m[j] for j in range(2,8))-k
        assert e>=0
        c=F(factorial(2*k))
        for j,a in enumerate(m,1):
            c/=factorial(a)*factorial(j)**a
        total+=c*d**e*hm(m[0])*F("1.04")**m[1]*F("2.3")**sum(m[2:])
    return total
D2,D4,D6,D8=map(F, [".068",".0046",".00032",".000023"])
for k,cap_m in enumerate([D2,D4,D6,D8],1):
    assert hm(2*k)*d**k<cap_m
R4,R6,R8=map(F,[".0049",".078","1.16"])
for k,cap_r in enumerate([R4,R6,R8],2):
    assert brem(k)<cap_r
# Polynomial enclosures by expansion about a=1, z=a−1 in [.015,.04].
lo_z,hi_z=F(".015"), F(".04")
def interval(poly):
    lo=hi=F(0)
    for j,a in enumerate(poly):
        lo+=a*(lo_z if a>=0 else hi_z)**j
        hi+=a*(hi_z if a>=0 else lo_z)**j
    return lo,hi
assert interval([24,96,216,240,105])[0]>=24  # c0
assert interval([-96,-432,-720,-420])[0]>=-115  # c1
assert interval([72,240,210])[0]>0  # c2
assert interval([-16,-28])[0]>=-18 # c3
L22=F(24)-115*D2-18*D6-42*R4-12*R6-R8
L11=interval([2,4,3])[0] + interval([-4,-6])[0]*D2-R4
B01=hi_z+D2
B02=3*hi_z**2+6*hi_z*D2+D4+R4
B12=-interval([0,-12,-24,-15])[0]+interval([12,48,45])[1]*D2-interval([-8,-15])[0]*D4+D6+7*R4+R6
assert L22>F("13.87") and L11>F("1.706") and B12<F("1.657")
tail= F("1.001")*(2**9-1)*p400+F("1e-100")
assert max(bell([d*(F("2.3")+400*F("1.04")),d*F("1.04")]+[F("2.3")*d**k for k in range(2,7)])[1:]) < 1
assert tail<F("1e-55")
tiny=F(56)*tail/(F(".969")*d_min**4) # conservative row-sum product of C0, each <=10; actual max <=100, use tighter below
tiny=100*tail/(F(".969")*d_min**4)
assert tiny<F("1e-19")
L00=1-tiny
P2=L11-tiny-(B01+tiny)**2/L00
P3=L22-tiny-(B02+tiny)**2/L00-((B12+tiny)+(B01+tiny)*(B02+tiny)/L00)**2/P2
assert P2>F("1.694") and P3>F("12.24") and L00*P2*P3>20
print("S03_J5_RATIONAL_PASS")
