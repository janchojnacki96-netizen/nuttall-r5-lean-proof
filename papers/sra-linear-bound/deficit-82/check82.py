"""Stage 82. Exact phase identities and finite Arb tests of the Taylor model.
The polynomial tests use a rescaled c and k, not physical determinant data.
"""
import sympy as s
from flint import arb, acb, acb_poly, ctx

if not __debug__:
    raise SystemExit("Run Python without -O")


def phases():
    z,c,n,b,xi = s.symbols("z c nu b xi", positive=True)
    r = z/(1+2*c*z/n)
    lam = xi*r/(2*n)
    den = 1-2*c*r/n
    # Logarithms combine on positive arguments as a single quotient.
    assert s.cancel(r/den-z)==0
    assert s.cancel((2*lam/xi)/den - z/n)==0
    assert s.cancel(b**2*n/r-2*c*b**2+xi**2*r/(4*n)-xi**2*r/(4*n)-b**2*n/z)==0
    print("Inverse contour map, logarithmic quotient and phase identity: exact")


def test(B,U):
    # u=t/B, A=B^16, K=B^4, c=U/B^2, V=c/K.
    # Fix J=4, j=16. L=-4ct^2+Vt^3, F=L-cB^(3/2)(t/B)^64.
    B = arb(B)
    tau = B**(-128)
    M = 8*U
    k = 10**8
    loss = U/B.sqrt()
    H = 4*U-loss/2
    f = {2:-4*arb(U), 3:U/B**3, 64:-loss}
    # Here V*B^3=(U/B^2)*B^3/B^4=U/B^3.
    p = [arb(1)]
    for i in range(1,M+1):
        p.append(sum((j*f[j]*p[i-j] for j in f if i>=j),arb(0))/i)
    assert all(abs(t)<H.exp() for t in p)
    P = acb_poly(p)
    for j in range(128):
        u = acb(0,arb.pi()*j/64).exp()
        F = sum(f[i]*u**i for i in f)
        assert F.real<H
    ntest = 0
    for u in [acb(0), acb(1)/4, acb(1,1)/8, acb(3,4)/5,
              acb(2/B,arb(1)/4), acb(1/B,arb(3)/4), acb(0,1),
              acb(0,2), acb(1/B,6), acb(4,3), acb(0,12)]:
        r = abs(u)
        L = f[2]*u**2+f[3]*u**3
        F = L+f[64]*u**64
        D = 4*U+M*(r.log() if r>1 else arb(0))
        assert abs(P(u))<D.exp()
        inside = r < arb("1.00000001")
        E = P(u)-F.exp() if inside else P(u)
        assert abs(E)<(4*U*r*r-loss/3).exp()
        if r<arb("0.25000001"):
            assert abs(E)<arb(-6*U).exp()
        if abs(u.real)*B<arb("2.00000001") and r<10:
            D = L.real
            assert abs(P(u))<(D+arb("1e-6")).exp()
        # Taylor coefficients after shifting the scaled variable u.
        shift = P(acb_poly([u+tau/B,1]))
        scale = 2*(r+tau/B)
        total, factor = abs(shift[0]),arb(1)
        for j in range(1,M+1):
            factor *= scale*j/(k-j+1)
            total += abs(shift[j])*factor
        assert total<(D+arb("0.001")).exp()
        ntest += 1
    print("M=%d: %d coefficients, 128 circle samples, %d value/error/derivative checks"
          %(M,M+1,ntest))


if __name__=="__main__":
    ctx.prec = 2304
    phases()
    test(2**16,32)
    test(2**18,64)
