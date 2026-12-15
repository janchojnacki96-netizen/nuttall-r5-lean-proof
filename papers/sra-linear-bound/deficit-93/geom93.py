"""Kontrole symboliczne wzorów D7 i D8 w etapie 93.

P jest dodatnim parametrem. Współczynniki zawierające pi zapisujemy
przy pi = 2 P. Porównujemy algebraiczne tożsamości w punkcie styku.
Skrypt nie testuje analitycznych oszacowań reszty.
"""
import sympy as sp

def check(label, actual, target):
    residual = sp.factor(sp.simplify(actual - target))
    if residual != 0:
        raise ArithmeticError(f"{label} — reszta {residual}")
    print("OK", label)

a, P, rho, k, y, F, u, beta = sp.symbols("a P rho k y F u beta", positive=True)
Fp, Bp = sp.symbols("Fp Bp", real=True)
R, r = sp.symbols("R r", positive=True)
k3 = sp.Symbol("k3", real=True)
# U' = u. Zachowujemy dowolną trzecią pochodną funkcji pod minimum.
phi = k*(R-rho)**2/2 + k3*(R-rho)**3/6
j = 1 + R*sp.diff(phi,R)
K = 1 + rho**2*k
ratio_log = phi + j - 1 - sp.log(j)
check("Pierwsza pochodna Rj", sp.diff(R*j,R).subs(R,rho), K)
check("Znikanie pierwszej pochodnej logarytmu", sp.diff(ratio_log,R).subs(R,rho), 0)
curvature = sp.diff(ratio_log,R,2).subs(R,rho)
check("Krzywizna logarytmu ilorazu", curvature, k*K)
rho_y = u/K
Qyy = 4*a*rho*curvature*rho_y**2
G = Qyy/(4*P)
lam = 2*rho*F/P
Gstar = F*G/lam
check("Współczynnik Gaussa w zmiennej poprzecznej", Gstar, a*k*u**2/(2*K))

# D7. Dwie pochodne Q względem kąta lub położenia. Fazę F
# i jej pochodną traktujemy niezależnie po sprawdzeniu relacji H.
H, tau = sp.symbols("H tau", positive=True)
Fext = a*(tau - (H-y/(2*a))/(H+y/(2*a)))
check("Pochodna kątowa rozszerzenia F",
      (H*sp.diff(Fext,H)).subs(H,1), -y*sp.diff(Fext.subs(H,1),y))
i = sp.I
Qypsi = i*y*Qyy - 4*i*(u*F+rho*Fp)
Upsi = i*y*u - i*rho*F/a
Qpsipsi = i*y*Qypsi - 4*i*(Upsi*F-rho*i*y*Fp)
lam1 = i*Qypsi/(2*P)
c = Fp-F*lam1/lam
check("Różnica nachyleń c", c, 2*y*Gstar-u*F/rho)
Qpsi = -4*i*rho*F
D2 = sp.re(Qpsipsi/(4*P) + (1/(8*P**3)-i/(8*P**2))*Qpsi**2)
check("Współczynnik D2", D2, -y**2*G+2*y*u*F/P-rho*F**2/(a*P)-lam**2/(2*P))
d = 2*P*(D2/lam**2+c**2/(4*Gstar*lam*F))
target_d = P**2/(2*a*rho**3*k)-1
check("Dokładne tłumienie", d, target_d)

# D8. Przy stałym x iloczyn rR pozostaje stały w całce gamma.
r0 = 1 + 4*beta**2/(a*rho)
rSr = (-r+j+4*beta**2/(a*R)).subs(R,rho*r0/r)
check("Równanie siodła gamma", rSr.subs(r,r0), 0)
minus_hess = sp.factor(-sp.diff(rSr/r,r).subs(r,r0))
check("Krzywizna siodła gamma", r0**2*minus_hess, K)
Jg = 1/sp.sqrt(minus_hess)
Bc = F/y*(y/a)*u/(rho*r0/a)*Jg
check("Gęstość Bc", Bc, F*u/(rho*sp.sqrt(K)))
C0 = 2*Bc*F**sp.Rational(3,2)/(sp.E*lam**sp.Rational(5,2)*sp.sqrt(Gstar))
check("Stała C0", C0,
      P**sp.Rational(3,2)*sp.sqrt(1+target_d)/(sp.sqrt(2)*sp.E*rho**2))
# Sprawdzamy współczynnik dowolnego wpisu wektora przy W_T bez dzielenia przez W_T.
v = sp.sqrt(2*P/(lam*F))/2*(y-c/(2*Gstar))*rho_y*Bp
check("Wektor v", v, (1+target_d)*rho**sp.Rational(3,2)*Bp/P)
