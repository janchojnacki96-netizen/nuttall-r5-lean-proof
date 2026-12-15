"""Independent check of K by the gamma product of the limiting Toda model.

Only the frozen coefficients at epsilon = 0 are used here. The analytic
error estimates and the replacement of a by A require a separate proof.
Dependencies: SymPy, mpmath.
"""
import sympy as sp
import mpmath as mp
if not __debug__:
    raise SystemExit("Run without -O")

x, h, m, u = sp.symbols("x h m u", positive=True)
i = sp.Symbol("i", positive=True, integer=True)
j = sp.Symbol("j", integer=True)


def D(f):
    return sp.diff(f, x, 2)-sp.diff(f, x)


# In this model the x-dependent part of every Lambda_i equals -2x.
mu = -9*x/4-x+x/2
tri = sp.summation(1-j/i, (j, 1, i-1))
slope = 1-(D(mu)+D(-2*x)*tri)/m
shift = sp.simplify(m*(1-i/m-slope))
assert shift == sp.Rational(7, 4)
sigma = sp.diff(sp.log(1-h-shift*u), u).subs(u, 0)
assert sp.simplify(sigma+7/(4*(1-h))) == 0
print("Exact limiting B_i=(i/m)(1-i/m-7/(4m))")
print("Sigma=-7/[4(1-h)]")

# For q=m/2 the exact product is
# Gamma(m/2+1) Gamma(m-shift) / (Gamma(m/2-shift) m^m).
# Apply Stirling to each Gamma(t*m+b) retaining its constant.
def stirling(t, b):
    v = t*m
    return (v+b-sp.Rational(1, 2))*sp.log(v)-v+sp.log(2*sp.pi)/2


half = sp.Rational(1, 2)
prod = stirling(half, 1)+stirling(1, -shift)-stirling(half, -shift)-m*sp.log(m)
log_c = sp.simplify(sp.expand_log(prod+m-sp.log(m)/2))
# P_0 contributes 2 pi^2 / sqrt(a), and sqrt(m/a)=sqrt(pi) exp(L/2).
norm = sp.simplify(2*sp.pi**2*sp.sqrt(sp.pi)*sp.exp(log_c))
assert sp.simplify(norm-sp.pi**3/2**sp.Rational(5, 4)) == 0
print("exp(N1) = pi^3 / 2^(5/4)")

# Reconstruct the prefactor from angular and transverse Gaussians.
P = sp.pi/2
F, lam, Gstar = P/sp.sqrt(2), P, 1/(sp.sqrt(2)*P)
aj = sp.Symbol("aj", positive=True)
X = sp.sqrt(aj/(lam*F))
pair = 4/(2*sp.pi)*aj**2/(lam*X)**sp.Rational(9, 2)
C0 = pair*sp.sqrt(sp.pi*X/F)*sp.sqrt(sp.pi/Gstar)*sp.exp(-1)
assert sp.simplify(C0-2/(sp.E*sp.sqrt(sp.pi))) == 0
# nu^2 contributes pi^2. The shift sigma=sigma_c-1/m contributes e.
K = sp.simplify(C0*sp.pi**2*sp.E/norm)
assert sp.simplify(K-2**sp.Rational(9, 4)/sp.pi**sp.Rational(3, 2)) == 0
print("K = 2^(9/4) / pi^(3/2) =", sp.N(K, 17))

# Finite products in the same model, with the discrete triangular sum
# reconstructed directly rather than evaluated by gamma functions.
mp.mp.dps = 60
for n in (128, 512, 2048, 8192):
    vals = [mp.mpf(k)/n*(1-(mp.mpf(11)/4+(k-1))/n) for k in range(1, n//2+1)]
    prod_n = mp.fprod(vals)*mp.exp(n)/mp.sqrt(n)
    norm_n = 2*mp.pi**2*mp.sqrt(mp.pi)*prod_n
    K_n = 2*mp.pi**mp.mpf("1.5")/norm_n
    rel = K_n/(2**mp.mpf("2.25")/mp.pi**mp.mpf("1.5"))-1
    assert abs(rel) < 4/n
    print("m=%d, m times relative error in limiting model = %s" % (n, mp.nstr(n*rel, 13)))
