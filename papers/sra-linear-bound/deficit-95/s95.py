"""Finite checks for the moving endpoint, stage 95.

The numerical model chi(z)=(1-z/2)^q tests the contact identities, including
the derivatives. It does not construct the stopped Sra matrix or certify the
asymptotic error estimates. Run with Python 3 and mpmath.
"""
import mpmath as mp

if not __debug__:
    raise SystemExit("Run without -O")


def close(x, y, tol="1e-42"):
    assert abs(x-y) <= mp.mpf(tol)*(1+abs(y)), (x,y)


def parameters(m, s, initial_a):
    L = lambda a: mp.log(m/(mp.pi*a))
    a = mp.findroot(lambda x: L(x)-2*x-16*s/L(x), initial_a)
    close(L(a)**2-2*a*L(a),16*s)
    return a, L(a)


def contact(m, q, initial_a, s):
    P, beta = mp.pi/2, mp.pi/8
    a, L = parameters(m, s, initial_a)
    alpha, N, tau = a/L, mp.sqrt(m/a), 2*q/m
    p = a*(tau-1)
    B = 8*alpha*(beta**2+s)
    # Exact minimizer when m^(-1) log chi(z)=tau/2 log(1-z/2).
    p1 = p+B/(2*a)
    rho = mp.sqrt(p1*p1+2*B)-p1
    lognorm = -(1+p*mp.log(2))/a
    phi = lambda z: lognorm+p/a*mp.log(z/a)+B/(a*z)-tau*mp.log(1-z/(2*a))
    close(mp.diff(phi, rho), 0)
    assert mp.diff(phi, rho, 2)>0
    sigma_c = phi(rho)
    y_c = a*mp.log1p(tau*rho/(a-rho/2))

    def endpoint(y, psi):
        H = mp.exp(1j*psi)
        theta = y/a
        x = theta*H
        t = mp.expm1(x)
        r0 = tau+t/2
        S = -r0+tau*(mp.log(r0)-mp.log(t/x)+mp.log(1-t/(2*r0)))
        M = (H+theta/2)/(1+theta*H/2)
        U = a*theta**tau*mp.exp(lognorm-1-S-sigma_c)*M
        Q = 16*s+2*L*(U-a*t)
        if psi == 0:
            z = a*t/r0
            j = r0-B/(a*z)
            Ubr = a*t-B/a
            close(j,1+z*mp.diff(phi,z))
            close(Ubr,z*j)
            close(mp.log(U/Ubr),phi(z)-sigma_c+j-1-mp.log(j))
        return U,Q

    for offset in (-mp.mpf(".02"),mp.mpf(".01")):
        endpoint(y_c+offset,0)
    U,Q = endpoint(y_c,0)
    close(U,rho)
    close(Q,-P**2)
    close(mp.diff(lambda y: endpoint(y,0)[1],y_c),0)
    lam = -mp.diff(lambda psi: endpoint(y_c,psi)[1],0)/(2*P*1j)
    F = p+y_c/(1+y_c/(2*a))
    close(lam,L*rho*F/(a*P))
    T = mp.pi*N*mp.sqrt(alpha/(2*rho))
    close(T,N*mp.sqrt(mp.pi*F/lam))
    close(2*L*rho/(a*2*P),lam/F)
    return N,rho,T


def move(initial_a):
    mp.mp.dps = 95+initial_a
    y0 = mp.pi/mp.sqrt(8)
    m = mp.nint(mp.pi*initial_a*mp.exp(2*initial_a))
    a0,_ = parameters(m,0,initial_a)
    p = (y0-1)/mp.log(a0)
    q = mp.nint(m*(1+p/a0)/2)
    N0,rho0,T0 = contact(m,q,a0,0)
    _,rho1,T1 = contact(m,q,a0,1/N0**2)
    ratio_rho = (rho1-rho0)*N0**2/(4/y0)
    ratio_T = (T0-T1)*N0/(mp.pi/y0**mp.mpf("2.5"))
    assert abs(ratio_rho-1)<mp.mpf(".1") and abs(ratio_T-1)<mp.mpf(".1")
    print("a0 approximately %d, normalized changes of rho and -T:" % initial_a,
          mp.nstr(ratio_rho,13),mp.nstr(ratio_T,13))


if __name__ == "__main__":
    for initial_a in (10,40,120):
        move(initial_a)
    print("Six numerical contact checks passed for the model determinant.")

