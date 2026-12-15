"""Exact symbolic checks of the limiting contact geometry in stage 93.

SymPy only. These identities check the local model, not its error bounds.
The prefactor is evaluated both with and without the endpoint density.
"""
import sympy as sp

if not __debug__:
    raise SystemExit("Run without -O")

I = sp.I
P, p, Y, y = sp.symbols("P p Y y", positive=True)
v, x, psi, eta = sp.symbols("v x psi eta", real=True)
S = Y+p
C = S-p*sp.log(y/Y)
Q = 2*y**2-4*y*C*sp.exp(I*psi)


def check(left, right):
    assert sp.simplify(sp.cancel(left-right)) == 0, (left, right)


def at_contact(f):
    return sp.simplify(f.subs({y: Y, psi: 0}))


# At contact sqrt(Q) = iP with P = pi/2. Keep P symbolic in the
# Taylor coefficients. Expand the inverse relation Q=(iP+log(1-iz))^2.
check(at_contact(Q), -2*Y*(Y+2*p))
check(at_contact(Q.diff(y)), 0)
q1 = at_contact(Q.diff(psi))*x
q2 = at_contact(Q.diff(y, 2))*v**2/2 + at_contact(Q.diff(psi, 2))*x**2/2
q2 += at_contact(Q.diff(y, psi))*v*x + 4*Y*eta
# eta is a normal shift, contributing 4Y eta to Q at second order.
z = sp.Symbol("z")
inverse = sp.series((I*P+sp.log(1-I*z))**2, z, 0, 3).removeO().expand()
z1 = q1/inverse.coeff(z, 1)
z2 = sp.expand((q2-inverse.coeff(z, 2)*z1**2)/inverse.coeff(z, 1))
lam = sp.simplify(I*z1.coeff(x))
lam1 = sp.simplify(I*z2.coeff(v, 1).coeff(x, 1))
J = z2.coeff(eta)
G = z2.coeff(v, 2)
D = sp.re(z2.coeff(x, 2))
check(lam, 2*Y*S/P)
check(lam1, 2*Y/P)
check(J, 2*Y/P)
check(G, S/(P*Y))
check(D, Y*S/P-2*(Y*S)**2/P**3)
check(z2, J*eta+G*v**2-I*lam1*v*x+(D+I*lam**2/2)*x**2)
print("Z1 and Z2 from the inverse map: exact")
print("lambda=2YS/P, lambda1=J0=2Y/P, G=S/(PY)")
print("D=YS/P-2(YS)^2/P^3, Im(Z2[x^2])=lambda^2/2")

# Radius theta=y/a, epsilon=1/a. First differentiate at fixed angle
# for the angular phase. Differentiate at fixed contour point X for u.
eps, X = sp.symbols("eps X", positive=True)
theta = y*eps
tau = 1+p*eps
M = (sp.exp(I*psi)+theta/2)/(1+theta*sp.exp(I*psi)/2)
slope = (M.diff(psi)/(I*M)).subs(psi, 0)
F_y = sp.simplify(sp.limit((tau-slope)/eps, eps, 0))
F = F_y.subs(y, Y)
check(F, S)
deriv = F_y.diff(y).subs(y, Y)
H = X/theta
M_fixed = (H+theta/2)/(1+theta*H/2)
density = (tau/y+M_fixed.diff(y)/M_fixed)/eps
density = sp.simplify(sp.limit(density.subs(X, theta), eps, 0)).subs(y, Y)
check(density, F/Y)
c = sp.simplify(deriv-F*lam1/lam)
check(c, 0)
Gstar = G/J
check(Gstar, S/(2*Y**2))
d = sp.cancel(2*P*(D/lam**2+c**2/(4*Gstar*lam*F)))
check(d.subs(P**2, 2*Y*(Y+2*p)), p/S)
print("F=S, c=0, G*=S/(2Y^2), d=p/S")

# A conjugate pair and two Poisson terms, Cauchy measure, stationary
# phase in x, Gaussian integration in v. Keep the density separate.
aj = sp.Symbol("aj", positive=True)
x0 = sp.sqrt(aj/(lam*F))
angular = sp.sqrt(sp.pi*x0/F)
transverse = sp.sqrt(sp.pi*lam/(F*G))
damping = sp.exp(-F*J/lam)
check(damping, sp.exp(-1))
prefactor = 4/(2*sp.pi)*aj**2*(lam*x0)**(-sp.Rational(9, 2))
prefactor *= angular*transverse*damping
check(prefactor, 2*F**sp.Rational(3, 2)/(sp.E*lam**sp.Rational(5, 2)*sp.sqrt(Gstar)))
check(prefactor*density, 2*F**2/(sp.E*Y*lam**2*sp.sqrt(G)))
zero = {p: 0, Y: sp.pi/sp.sqrt(8), P: sp.pi/2}
check((prefactor*density).subs(zero), 2/(sp.E*sp.sqrt(sp.pi)))
print("Prefactor before endpoint density: 2 F^(3/2)/(e lambda^(5/2) sqrt(G*))")
print("Endpoint density at fixed X: F/Y")
print("Full prefactor at p=0: 2/(e sqrt(pi))")
