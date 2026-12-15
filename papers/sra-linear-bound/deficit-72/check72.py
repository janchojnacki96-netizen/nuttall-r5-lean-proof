"""Independent finite checks of stage 72. Run with Python 3.12 without -O."""
import csv
import sys
from io import StringIO
from math import comb
from pathlib import Path

import sympy as sp
from flint import arb, ctx, fmpq, fmpq_poly

if not __debug__:
    raise SystemExit("Run without -O")

LAST = 16
ctx.prec = 256


def identities():
    y, a, p, q, v = sp.symbols("y a p q v", positive=True)
    F = sp.sqrt(a*a+v*v)-1-v*sp.asinh(v/a)
    assert sp.simplify(F.diff(v)+sp.asinh(v/a)) == 0
    f = (a*a+y*y)/(2*y)-1+v*sp.log(y/a)
    assert sp.factor(2*y**2*f.diff(y)-(y*y+2*v*y-a*a)) == 0
    ym = sp.sqrt(a*a+v*v)-v
    yp = sp.sqrt(a*a+v*v)+v
    assert sp.simplify(ym*yp-a*a) == 0
    assert sp.simplify(ym**2+2*v*ym-a*a) == 0
    assert sp.simplify((a*a+ym*ym)/(2*ym)-sp.sqrt(a*a+v*v)) == 0
    # Contact in the parabolic inequality, with C at its cap minus p.
    C = (a*a+y*y)/(2*y)-p
    E = 2*a*a+2*y*y-4*C*y*q-2*(C*y)**2*(1-q*q)/(a*a)
    assert sp.factor(E.subs(q,1)-4*p*y) == 0
    assert sp.factor(E.diff(q)-4*C*y*(C*y*q/(a*a)-1)) == 0
    x, s, D = sp.symbols("x s D")
    t = 1+v*x
    slope = 1+x*(v/(2*(1-s))+p-D/2)
    contraction = t*(1-s)/(1-t*s)*(1-x*D)/slope**2
    assert sp.factor(contraction.diff(x).subs(x,0)+2*p) == 0
    print("Saddle, parabolic contact and radius contraction identities OK")

    # xi0=A, xi=A+L. Y is the nonlinear variable used on the whole band.
    A,L,R,k,b = sp.symbols("A L R k b", positive=True)
    Y = x+x*x/(2*A)
    assert sp.expand((A+L+x)**2-(A+L)**2-2*A*Y-2*L*x) == 0
    inv = A*(sp.sqrt(1+2*y/A)-1)
    assert sp.simplify(Y.subs(x,inv)-y) == 0
    assert sp.simplify(inv.diff(y)**2*(1+2*y/A)-1) == 0
    star = k/b+sp.sqrt(A*A+(k/b)**2)-A
    assert sp.simplify((b*Y-k*Y.diff(x)).subs(x,star)) == 0
    log_der = b-k*Y.diff(x)/Y+k*Y.diff(x)/(R-Y)-Y.diff(x,2)/Y.diff(x)
    term = k*x*Y.diff(x)/(R-Y)
    H = b*x-k-k*x/(2*A+x)+term-x/(A+x)
    assert sp.factor(H-x*log_der) == 0
    assert sp.factor((H-term).diff(x)-b+2*k*A/(2*A+x)**2+A/(A+x)**2) == 0
    # On a ray in the direction q, the real part of the inverse derivative is positive.
    # Check the derivative exchange before using integration by parts.
    t = sp.symbols("t", real=True)
    ray = inv.subs(y,y+q*t)
    power = -(A+L+ray)**2/(4*q)
    assert sp.simplify(power.diff(t)-q*power.diff(y)) == 0
    print("Nonlinear window, normalizer, Gaussian and tilted moment identities OK")


def truncated_product(a,b,n):
    out = [fmpq_poly() for _ in range(n+1)]
    for i,ai in enumerate(a[:n+1]):
        for j,bj in enumerate(b[:n+1-i]):
            out[i+j] += ai*bj
    return out


def series():
    # r=z/y0, Q=d/y0. F(y0*r)/y0 = Q + sum a_i*r^(2i).
    Q = fmpq_poly([0,1])
    c = [fmpq(0)]
    for j in range(1,LAST+1):
        c.append(fmpq((-1)**j*comb(2*j-2,j-1),4**(j-1)*(2*j-1)*2*j))
    # Check the Taylor data separately by differentiating F twice.
    # (d^2/dr^2) F(y0*r)/y0 = -(1+r^2)^(-1/2).
    dd = fmpq_poly([c[j]*2*j*(2*j-1) for j in range(1,LAST+1)])
    test = dd**2*fmpq_poly([1,1])-1
    assert all(test[j] == 0 for j in range(LAST))
    assert dd[0] == -1
    # Lagrange coefficients of r as polynomials in Q.
    H = [Q]+[fmpq_poly([u]) for u in c[1:]]
    H2 = truncated_product(H,H,LAST)
    powers = H
    B = []
    for j in range(LAST+1):
        B.append(powers[j]*fmpq(1,2*j+1))
        assert all((-1)**j*x>=0 for x in B[j].coeffs()) and B[j]!=0
        powers = truncated_product(powers,H2,LAST)
    # Substitute r(t)=t*sum B_j*t^(2j) into the original equation,
    # retaining the full rational polynomial dependence on Q.
    rhs = [Q]+[fmpq_poly() for _ in range(LAST)]
    square = truncated_product(B,B,LAST)
    powers = [fmpq_poly([1])]
    for j in range(1,LAST+1):
        powers = truncated_product(powers,square,LAST-j)
        for i in range(LAST-j+1):
            rhs[j+i] += powers[i]*c[j]
    assert rhs == B
    assert B[1] == -Q**2*fmpq(1,2)
    assert B[2] == Q**3*fmpq(1,2)+Q**4*fmpq(1,24)
    print("Exact inverse substitution through order",2*LAST+1,"in t, symbolic Q OK")
    return B


def evaluate(poly, val):
    out = arb(0)
    for x in reversed(poly.coeffs()):
        out = val*out+arb(x)
    return out


def compare_sides():
    # Evaluate the two leading exponents without using the simplified
    # formula for the window normalizer or the minimum at the contact.
    b = arb.pi()/8
    sigma = 2*arb(2).sqrt()
    y0 = sigma*b
    for j in range(1,31):
        v = arb(2)**(-j)
        A = arb(2)**(j+4)
        ell = A.log()
        y = (y0**2+v*v).sqrt()-v
        lower = (y0*y0+y*y)/(2*y)-1-v*arb(2).log()-v*(ell-y.log())
        # x and Y measured in units of nu. k/nu=v and xi0/nu=sigma.
        x = v/b+(sigma*sigma+(v/b)**2).sqrt()-sigma
        Y = x+x*x/(2*sigma)
        normalizer = v*v.log()-v-v*Y.log()+b*x
        upper = y0-1-v*arb(2).log()+v*(8/(sigma*A)).log()+normalizer
        target = (y0*y0+v*v).sqrt()-1-v*((v/y0).asinh()+(2*A/y0).log())
        assert abs(lower-target)<arb("1e-60")
        assert abs(upper-target)<arb("1e-60")
    print("Both unsimplified exponents agree with the model to 1e-60 at 30 points")


def numeric(B):
    y0 = arb.pi()/arb(8).sqrt()
    d = y0-1
    l = y0.log()
    u = (y0*y0-1).sqrt()
    theta = (1/y0).acos()
    assert abs((u/y0).asin()-theta) < arb("1e-60")
    assert abs((arb.pi()/8)/(2*arb(2).sqrt())-y0/8) < arb("1e-60")
    b = [y0*evaluate(P,d/y0) for P in B]
    assert all(0<(-1)**j*v<u*theta**(2*j+1)/(2*j+1) for j,v in enumerate(b))
    C = [4*sum(comb(m,2*j)*l**(m-2*j)*b[j] for j in range(m//2+1))
         for m in range(2*LAST+1)]
    assert 4*d*l*l>0
    assert abs(C[2]-(4*d*l*l-2*d*d/y0))<arb("1e-60")
    assert arb("-0.017190469218146")<C[2]<arb("-0.017190469218145")
    print("Convergence radius in t =", (1/theta).str(28))
    print("Shift alone, coefficient C2 =", (4*d*l*l).str(28))
    for j in range(5):
        print("C"+str(j),"=",C[j].str(28))

    # Verify a bracket on each side of the actual positive model root.
    for X in (1,2,4,8,16):
        approx = sum(v/arb(X)**(2*j+1) for j,v in enumerate(b))
        ratio = theta/X
        n = 2*LAST+3
        bound = u*ratio**n/(n*(1-ratio*ratio))
        def residual(x):
            return (y0**2+x**2).sqrt()-1-x*(x/y0).asinh()-X*x
        assert approx-bound>0
        assert residual(approx-bound)>0 and residual(approx+bound)<0
        print("X =",X,"model root in",arb(approx,bound).str(18),
              "tail bound",bound.str(6))
    # In the shifted basis the coefficient multiplies X^(-power).
    # In D_r the same row number m is the exponent of 1/L_r.
    out = StringIO()
    w = csv.writer(out,lineterminator="\n")
    w.writerow(["m","C_m_for_D_r_Arb","power_in_1_over_X","c_j_for_z_Arb","c_j_over_y0_polynomial_x_equals_d_over_y0"])
    for m,c in enumerate(C):
        j = m//2
        w.writerow([m,c.str(28),m+1 if m%2==0 else "",
                    b[j].str(28) if m%2==0 else "",str(B[j]) if m%2==0 else ""])
    path = Path(__file__).with_name("coefficients72.csv")
    if sys.argv[1:]==["--write-table"]:
        path.write_text(out.getvalue(),encoding="utf-8")
    elif sys.argv[1:]:
        raise SystemExit("Usage: python3 check72.py [--write-table]")
    assert path.read_text(encoding="utf-8")==out.getvalue()
    print("Coefficient table matched. Finite tests are not a proof of (1).")


if __name__=="__main__":
    identities()
    compare_sides()
    numeric(series())
