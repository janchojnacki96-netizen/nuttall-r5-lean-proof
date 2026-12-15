"""Kontrole symboliczne etapu 91. Wymaga Pythona 3 oraz SymPy."""
import sympy as sp

def check(label, actual, expected):
    residual = sp.factor(sp.cancel(actual - expected))
    if residual != 0:
        raise ArithmeticError(f"{label} — reszta {residual}")
    print("OK", label)

a, y, b, t, z = sp.symbols("a y b t z", positive=True)
H, x, tau, L, ell = sp.symbols("H x tau L ell")
theta = y/a
# §2. W pochodnej po y ustalamy x. Dopiero następnie x = theta H.
U = y**tau*(a*x/y + theta/2)/(1+x/2)
check("Pochodna logarytmiczna u przy stałym x",
      (sp.diff(U, y)/U).subs(x,theta*H),
      tau/y + (-H/y + 1/(2*a))/(H + theta/2))
# §3. Dwa składniki theta.
K = z**(-sp.S.Half)*sp.exp(-b/z)
check("Pierwsza pochodna wyrazu Poissona",
      sp.diff(K, z)/K, -1/(2*z) + b/z**2)
check("Druga pochodna wyrazu Poissona",
      sp.diff(K, z, 2)/K, 3/(4*z**2) - 3*b/z**3 + b**2/z**4)
# §3. Wyraz główny przy z = -i b t + O(t^2) dla modelu wielomianowego.
c, d = sp.symbols("c d")
leading = sp.limit(t**3 * sp.diff(1/(-sp.I*b*t + c*t**2 + d*t**3), t, 2), t, 0)
check("Współczynnik drugiej pochodnej 1/z", leading, 2*sp.I/b)
# §4. Na okręgu jednostkowym d/dpsi = i H d/dH, |M| = 1.
M = (H + theta/2)/(1 + theta*H/2)
speed = H * sp.diff(M, H)/M
check("Pochodna argumentu M",
      speed, (1-theta**2/4)/(1+theta*(H+1/H)/2+theta**2/4))
check("Zerowa krzywizna argumentu M w zerze",
      (sp.I*H*sp.diff(speed,H)).subs(H,1), 0)
# Bilans parametrów.
check("Zapas przy kontakcie", 11*L/4 - (3*L/4 - 200*ell) - (2*L + 100*ell), 100*ell)
check("Potęga a po oszacowaniu normy", 8+2-100, -90)
print("Kontrole obejmują tożsamości algebraiczne. Osłony jednostajne wymagają dowodu analitycznego.")
