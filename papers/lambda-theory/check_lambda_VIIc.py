"""Exact rational checks of the constants for Lambda VIIc, Python 3."""
from fractions import Fraction as F
from math import factorial, comb
from check_lambda_VII import atan, log_bounds

if not __debug__:
    raise RuntimeError("Run without -O")


def exp_lower(x):
    assert x > 0
    return sum(x**j/factorial(j) for j in range(30))


def log_upper(x):
    return log_bounds(x)[1] if x >= 1 else -log_bounds(1/x)[0]


H = 3_000_175_332_800
P = 12_363_153_437_138
N = P-10
a = F("4.28")
theta = F(".988")
p = 16*atan(F(1,5),18)-4*atan(F(1,239),9)
pp = 16*atan(F(1,5),19)-4*atan(F(1,239),8)
z, zz = H/(2*pp), H/(2*p)
assert z*(log_bounds(z)[0]-1) > P-F("1.776")
assert zz*(log_upper(zz)-1) < P-F("1.775")
assert log_upper(zz)/(2*p) < a
assert log_upper((H+50)/(2*p))/(2*p) < F("4.29")
u = log_upper(H+50)
assert u < 29
err = F(".112")*u+F(".12567")*log_upper(u)+F("2.8992")+F(1,50*30_610_046_000)
assert err-F(7,8) < F("5.665")
assert err+F(7,8)-F("1.775") < F("5.64")
assert (P-F("1.776")-F("5.665")-N+1-F(1,2))/a > F(".714")
assert H-F(N,a)-F(".714") > 30_610_046_000
assert (1-2/(F("5.558691")*29))*F("1.0001") < theta
assert F("1.0001")**2*(1-F(1,4*H*H)) > 1
print("OK: counts, zero-free strip, angle and initial distance")


def dist(j):
    return F(".714")+max(0, (2*j-F("5.64"))/F("4.29"))


def upper_second(j):
    d = dist(j)
    return theta**2*(F(1,H**2)+F(3,2)*(
        sum(1/(d+F(2*i+1,2)/a)**2 for i in range(5))+a/(d+5/a)))


def bernstein(m, c, t):
    # On each [l/10,(l+1)/10], first substitute x=(l+v)/10.
    # Convert the resulting Taylor coefficients to Bernstein degree 9.
    poly = [t*(-1)**k/factorial(2*k+1) for k in range(10)]
    poly[0] -= c*m
    poly[1] += c
    for l in range(250):
        coeff = [sum(poly[k]*comb(k,i)*l**(k-i)/10**k
                     for k in range(i,10)) for i in range(10)]
        for j in range(10):
            assert sum(coeff[i]*comb(j,i)/comb(9,i) for i in range(j+1)) > 0
    assert c*(25-m) > t/5


qsum = F(0)
for j, m, c, q in [(1,"8.71",".029",".308"), (2,"8.71",".029",".308"),
                     (3,"7.81",".0245",".209"), (4,"4.95",".0173",".086")]:
    m, c, q = map(F, (m,c,q))
    assert upper_second(j) < m
    bernstein(m,c,q)
    bernstein(m,c,F(1))
    qsum += q
    print("OK: pair", j, "moment below", m, "ratio at most", q)
assert qsum == F(".911")

d = F("1.73")
assert dist(5) > d
assert a*theta**2/4 < F("1.046")
vmax = F(5,4)*51/H
assert vmax < F(1,10**9)
# Bounds on 2*(cosh(v)-1)/v^2 and sinh(v)/v by geometric majorants.
assert F(1,1)/(1-vmax**2) < (F("1.251")/F("1.25"))**2
assert F(1,1)/(1-vmax**2) < F("1.0001")
assert F(1,1)/(1-F(1,H**2)) < F("1.0001")
b = F("1.251")/2
I = (1+b)*log_upper(1+b)+(1-b)*log_upper(1-b)
assert a*I < F("1.806")
assert p*F("1.25")/theta-F("1.806") > F("2.15")
assert p*d*F("1.25")/theta > 6
assert 2*F("1.0001")**2 / ((1-1/exp_lower(F(12)))*exp_lower(F(1))) < F(".74")
r = F(".74")/exp_lower(F("2.15")*d)/(1-F("1.046")/d)
ratio = 1/exp_lower(F("2.15")*2/F("4.29"))
assert r/(1-ratio) < F(".074")
assert F(".911")+F(".074")+F(".001") < 1
print("OK: exponential sum, near pairs 5 and above")
assert 18*log_upper(F(10)) < F(".97")*50
assert 40*log_upper(F(10)) < F(".97")*H
assert log_upper(F(2)) < F(".97")
tail = 20*40*2*F(1,10**18)+20*3*H**2*F(4,10**40-4)
assert 400*tail/(1-tail) < F(".001")
print("OK: far pairs and parity correction. n <=", N)
