"""Exact finite checks for Lambda IV. Python 3 and SymPy 1.14, no input files."""
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")

x, t = sp.symbols("x t", real=True)
w = sp.Symbol("w", positive=True)


def apply(poly, f):
    return sp.expand(sum(a * sp.diff(f, t, n) for (n,), a in sp.Poly(poly, x).terms()))


def hankel(f, r):
    derivatives = [sp.diff(f, t, n) for n in range(2*r-1)]
    return sp.Matrix(r, r, lambda i, j: derivatives[i+j])


def is_zero(f):
    return sp.simplify(sp.expand(f)) == 0


# Shift x = s + 1 and factor out exp(-t). This preserves Hankel signs.
F = x * (x**2 + w**2) / (1 + w**2)
A = (1 + w**2) / w**2
K = A * (1 - sp.cos(w*t))
H = 1 + 2*sp.cos(w*t)
assert is_zero(apply(sp.diff(F, x), K) - H)
assert is_zero(apply(F, K))
assert is_zero(-hankel(K, 2).det() - A**2*w**2*(1-sp.cos(w*t)))
assert is_zero(-hankel(K, 3).det() - A**3*w**6)
assert is_zero(hankel(K, 4).det())
assert is_zero(hankel(H, 3).det() + 4*w**6)
print("OK: tied poles, W2-W4, index witness and F'(D)K, all w > 0")

# Shift x = s + 2. A real double pole at -1 and a double pair at -2 +/- i.
F2 = (x-1)**2 * (x**2+1)**2 / 25
# Partial fractions give the inverse after multiplication by exp(2t).
K2 = sp.inverse_laplace_transform(1/F2, x, t, noconds=True).replace(
    sp.Heaviside, lambda *args: sp.S.One
)
H2 = 2*sp.exp(t) + 4*sp.cos(t)
assert is_zero(apply(sp.diff(F2, x), K2) - H2)
assert is_zero(apply(F2, K2))
assert is_zero(hankel(H2, 3).det() + 128*sp.exp(t))
filtered = apply((x-1)**2, K2)
assert is_zero(filtered - 25*(sp.sin(t)-t*sp.cos(t))/2)
print("OK: repeated poles, filtering, index witness and F'(D)K")
