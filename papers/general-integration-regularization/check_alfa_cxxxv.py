"""CXXXV and CXXXVIII. Scalar tests, not a bound on the true determinants."""
from math import comb
from mpmath import mp

mp.dps = 100


def profile(x):
    y = 1-(1-x)**4
    v = mp.atanh(y)
    return mp.cosh(v)/v*(mp.acos(y)-mp.pi*(1-x)**3/2)


c1, c2 = [profile(mp.mpf(1)/j) for j in (3, 6)]
assert abs(c1-mp.mpf("0.263705519288349954597336884922")) < mp.mpf("1e-30")
assert abs(c2-mp.mpf("0.239693494520626764657408173610")) < mp.mpf("1e-30")
assert 3*mp.pi/8-1 < c2 < c1
assert mp.diff(profile, mp.mpf(1)/3) > 0

for n in range(4, 204):
    w = mp.exp(-n*n)
    b1 = mp.diff(lambda z: mp.exp(-n)*(-mp.expm1(-w*z)), 0)
    assert abs(mp.log(b1) + n+n*n) < mp.mpf("1e-90")
    gap = mp.log1p(mp.mpf(1)/n)/3 - mp.log1p(w)
    assert gap >= 1/mp.mpf(6*(n+1))

# r_j=floor(exp(V)). Use V-1 <= log r_j <= V to avoid enormous r_j.
for j in range(6, 61):
    L = 2**j * mp.log(2)
    V = 2*L-mp.sqrt(L)
    assert 1 / mp.mpf(6) < L/(3*V) < L/(3*(V-1)) < 1/mp.mpf(3)
    assert (V-1)*mp.exp(mp.sqrt(L))/8 > mp.pi/2
    assert profile(L/(3*(V-1))) < c1

# I_z(1)=E exp(i*z*S_R)=cos(z)^R with S_R a symmetric random walk.
# Total variation over |z|<=a is cosh(a)^R, not exp(o(R)) at fixed a.
count = 0
for R in (16, 32, 64, 128, 256):
    nodes = [(mp.mpf(2*j-R)/R, mp.mpf(comb(R, j))/2**R) for j in range(R+1)]
    for a in [mp.mpf(1)/k for k in (2, 5, 10, 25)]:
        for z in [a, 1j*a, a*mp.exp(mp.j*mp.pi/4)]:
            value = mp.fsum(p*mp.exp(mp.j*R*z*x) for x, p in nodes)
            tv = mp.fsum(p*mp.exp(-R*z.imag*x) for x, p in nodes)
            assert mp.almosteq(value, mp.cos(z)**R, rel_eps=mp.mpf("1e-70"))
            assert mp.almosteq(tv, mp.cosh(z.imag)**R, rel_eps=mp.mpf("1e-90"))
            assert mp.log(tv)/R <= a*a/2
            count += 1
    assert mp.almosteq(mp.fsum(p*x*x for x, p in nodes), 1/mp.mpf(R))
print("PASS", count, "quadratic growth samples, 200 pairs, 55 subsequence bounds")
print("R(1/3), R(1/6):", mp.nstr(c1, 17), mp.nstr(c2, 17))
