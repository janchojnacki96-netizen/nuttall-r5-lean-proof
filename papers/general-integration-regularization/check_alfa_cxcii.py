"""Scalar checks in CXC-CXCII, without a claim about contour error bounds."""
import mpmath as mp
mp.mp.dps = 100

# Threshold as a function of position and cost. Derivatives use the
# implicit inverse, evaluated by local Newton iteration.
def F(mu, kind):
    if kind == 0:
        a = (1+mp.sqrt(1-2*mu))/mu
        return 2*(2-mp.log(a)-2/a)
    if kind == 1:
        return 2+mp.log(mu/2)
    return mp.log(mu)


for kind, mu in [(0, mp.mpf(".4")), (1, mp.mpf(".7")), (2, mp.mpf(".95"))]:
    s = 2 if kind == 2 else -2
    f = lambda m: F(m, kind)
    df, ddf = mp.diff(f, mu), mp.diff(f, mu, 2)
    assert df > 0 and ddf < 0
    h0 = -f(mu)/s
    def root(h, cost):
        return 1-mp.findroot(lambda x: f(x)+s*h-cost, mu)
    t = mp.mpf("1e-17")
    num = (root(h0+t,t)-root(h0-t,t)-root(h0+t,-t)+root(h0-t,-t))/(4*t**2)
    assert abs(num+s*ddf/df**3) < mp.mpf("1e-30")
    assert abs(root(h0,0)-(1-mu)) < mp.mpf("1e-94")

# Sum on a common path after factoring out the reference weight.
for y in (mp.mpf("12.5"), 12+7*mp.j, mp.j*110):
    for eps in (mp.mpf("1e-12"), mp.mpf("1e-30")):
        data = [(1-eps, -3), (mp.mpf(1), 5), (1+eps, -2)]
        exact = sum(c*mp.exp(-a*y) for a,c in data)
        B = lambda v: sum(c*mp.exp(-(a-1)*v) for a,c in data)
        assert abs(exact-mp.exp(-y)*B(y)) < mp.mpf("1e-65")*abs(exact)
        assert B(0) == 0 and abs(mp.diff(B, 0)+eps) < mp.mpf("1e-90")
        assert abs(mp.diff(B, 0, 2)+5*eps**2) < mp.mpf("1e-90")
for A in (4, 12, 50):
    delta = mp.exp(-A)
    cost = -mp.log(delta/A)
    assert abs(cost-A-mp.log(A)) < mp.mpf("1e-90")
print("CXC-CXCII: three Jacobians, cancellation identities and costs passed")
