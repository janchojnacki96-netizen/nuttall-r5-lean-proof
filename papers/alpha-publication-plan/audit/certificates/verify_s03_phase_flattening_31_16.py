from fractions import Fraction as F
from math import factorial, isqrt

def exp_lower(x, n=50):
    assert x >= 0
    return sum((x**k / factorial(k)
                for k in range(n + 1)), F(0))

def exp_upper(x, n=35):
    assert 0 <= x < n + 2
    p = sum((x**k / factorial(k)
             for k in range(n + 1)), F(0))
    return p + (x**(n+1) / factorial(n+1)) / (
        1 - x / F(n+2))

def ceildiv(a, b):
    return (a + b - 1) // b

def root_upper(n):
    v = isqrt(n)
    return v + (v*v < n)

t0, t1 = F(31,16), F(277,128)
pi_lower = F(157,50)

# Sektor zespolony i obie gałęzie Log.
assert t1 + F(3,50) < F(9,4)
assert 9*F(3,50) < F(11,20)
assert F(3,2)*F(3,50)/(t0-F(3,50)) < F(1,20)
assert 90000*(1-F(11,20)**2/2) > 75000

def X_lower(radius, sqrt_lower):
    a = t0 - radius
    assert a > sqrt_lower**2
    real_power = (
        a*sqrt_lower
        - 3*radius**2/(8*sqrt_lower)
    )
    return pi_lower*exp_lower(4*real_power)

assert X_lower(F(3,50), F(137,100)) > 90000
assert X_lower(F(3,200), F(693,500)) > 130000
assert t0 > F(139,100)**2
assert pi_lower*exp_lower(
    4*t0*F(139,100)) > 149000

# Maly zakres eta i globalny ogon gamma.
c, r = F(21,20), F(1,18)
assert exp_upper(c*r) < F(107,100)

a = c*F(107,100)/2
assert a/(1-a*r) < F(29,50)
assert (
    119*F(29,50)+c+F(9,4)+F(1,50000)
    < 75
)
assert F(3,180000)/(1-F(3,180000)) < F(1,50000)

# Globalne ogony < 10^-900.
assert 3*2**120*10**3399 < 27**2499
assert 100*10**3150 < 27**2250
assert (
    F(1200,1199)**120 - 1 + F(3,10**900)
    < F(1,9)
)

# Cauchy: pochodne S do rzedu 4.
Smax = F(1,8) + F(1,50000)
gap = F(9,200)

for k, cap in [(1,3),(2,124),
               (3,8300),(4,740000)]:
    assert factorial(k)*Smax/gap**k < cap

# R = 471*s^(3/2) + 60*log(s) - S.
lo, hi = F(19,10), F(11,5)
assert F(1413,2)*F(3,2)+60/lo+3 < 1100
assert F(1413,4)/F(137,100)+60/lo**2+124 < 400
assert (
    F(1413,8)/(lo*F(137,100))
    + 120/lo**3 + 8300 < 8500
)
assert (
    F(4239,16)/(lo**2*F(137,100))
    + 360/lo**4 + 740000 < 750000
)

# a = 1/(12*s^(3/2)).
amax, amin = F(33,1000), F(1,40)
assert 1/(12*lo*F(137,100)) < amax
assert (
    (1-F(1,2*80**2))/(12*hi*F(3,2))
    > amin
)
assert (
    (1-4*amin+4*amax**2)/(1+2*amin)
    < F(93,100)**2
)

assert 130000*6*F(137,100) > 1050000
assert 130000*36*lo*F(41,40) > 9000000

# Uniform derivatives of q, and real monotonicity from B_3>0.
assert 9*(1+amax)<10
assert 9*(1+3*amax+amax**2)<11
assert 81*(1+6*amax+amax**2+3*amax**3)<110
assert (F(12)*t0)**2*t0<F(100,3)**2
assert 4*(t0-F(3,50))*F(137,100)>10
D1model = F(93,100)/(2*lo)
D2model = F(300,137)*(
    F(93,100)/F(41,40)
    + (8*amax**2+2*amax**3)/F(41,40)**2
)
assert D1model < F(49,200)
assert D2model < F(21,10)

e3 = F(8500+11*400,9000000-400)
e2 = F(400+10*1100,1050000-1100)
e4 = F(750000+110*400,9000000-400)

assert F(49,200)+e3+e2 < F(13,50)
assert F(21,10)+e4+(22+e3)*e3 < F(12,5)
assert 10+e2 < 11
assert (
    149000*F(279,4)*F(103,100)-400
    > 3200**2
)

# Odwrotnosc fazy, promien 20.
h = F(1,140)
assert (
    (exp_upper(11*h)-1)/(11*h)-1
    < F(1,20)
)
assert 3200*h*F(19,20) > 20
assert 2*h < F(3,200)

d = 2*h*F(13,50)+h*h*F(12,5)
assert d == F(47,12250)
assert (
    exp_upper(400*(exp_upper(d)-1))-1
    < F(15,4)
)

# Wazone bloki: w_i=50+i.
# Kazdy skladnik zaokraglany W GORE.
N = 100
scale = 10**14
fac = [factorial(i) for i in range(N)]
rows = [0]*N

for i in range(N):
    for j in range(i % 2, N, 2):
        sq = root_upper(fac[i]*fac[j])
        for r in range(min(i,j)):
            k = i+j-2*r
            if k >= 4:
                rows[i] += ceildiv(
                    scale*(50+j)*sq,
                    (50+i)*fac[r]*20**k
                )

even = max(rows[::2])
odd  = max(rows[1::2])

assert 50*even < 13*scale
assert 50*odd  < 13*scale
assert F(15,4)*F(13,50) == F(39,40)

print("ALL STRICT TESTS PASSED")
print("Even upper:", even/scale)
print("Odd upper:", odd/scale)
print("Spectral margin > 1/40")
print("Interval: [31/16, 277/128]")
