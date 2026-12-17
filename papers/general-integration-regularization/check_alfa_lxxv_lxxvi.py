"""Alfa LXXV--LXXVI. Local algebra, rounding and scale diagnostics only.
No verification of contour estimates or a value of m_f(r).
"""
from mpmath import mp

if not __debug__:
    raise RuntimeError("Run without -O")

mp.dps = 70


def cancellation():
    # Keep expm1 at both levels, even when adding a gap to 1 loses precision.
    errors = []
    for gap in (mp.mpf(".02"), mp.mpf("1e-12"), mp.mpf("1e-45"), mp.exp(-1000)):
        b = mp.expm1(gap)
        for z in (mp.mpf(3), 2*mp.j, mp.mpc("0.3", "-5"), mp.mpc("-0.4", "1.21")):
            integral = mp.quad(lambda s: mp.exp(-s*b*z), [0, 1])
            stable = -mp.expm1(-b*z)/gap
            errors.append(abs(integral*(b/gap)*z/stable-1))
            if gap < mp.mpf("1e-40"):
                assert abs(stable/z-1) < mp.mpf("1e-39")
    assert max(errors) < mp.mpf("1e-55")
    print("PASS 16 factorizations (76.3), max relative error", mp.nstr(max(errors), 4))


def saddle():
    # Exact toy saddle for action B(x)-eps*exp(x+s), B(x)=i*omega*x.
    eps, omega = mp.mpf("0.03"), mp.mpf("0.047")
    def action(s):
        x = mp.log(mp.j*omega/eps)-s
        return mp.j*omega*x-eps*mp.exp(x+s)
    for gap in map(mp.mpf, ("0.1", "1e-5", "1e-23")):
        assert abs((action(gap)-action(0))/gap+mp.j*omega) < mp.mpf("1e-45")

    # Model phase arg(A_i/A_j)-omega0*Lambda*q/Q on the interval of LXXV.
    L = mp.mpf(60)
    Q = mp.exp(L)
    width = 1/L**2
    omega0 = mp.mpf("1.56")
    cases = 0
    for lam in (mp.mpf("0.25"), 1, L, L**2, L**3, 10*L**3, L**5):
        for arg in (0, mp.pi):
            lo = Q*mp.exp(-3*width/4)
            hi = Q*mp.exp(-width/4)
            phase = lambda q: arg-omega0*lam*q/Q
            if lam > L**3:
                cycle = mp.ceil(phase(hi)/(2*mp.pi))
                q = mp.nint((arg-2*mp.pi*cycle)*Q/(omega0*lam))
                assert lo-1 <= q <= hi+1 and abs(mp.sin(phase(q)/2)) < mp.mpf("1e-14")
            else:
                q = max((mp.nint(lo+(hi-lo)*s/32) for s in range(33)),
                        key=lambda t: abs(mp.cos(phase(t)/2)))
                for factor in (mp.mpf(".01"), 1, 100):
                    assert abs(1+factor*mp.exp(mp.j*phase(q))) > (1+factor)/(100*L**2)
            cases += 1
    print("PASS 3 saddle differences, 14 phase selections including integer rounding")
    assert cases == 14


def scales():
    # Choose sigma0 strictly below sigma_k also for gamma*sigma_k=1.
    sigma = mp.mpf("0.438165")
    for a in map(mp.mpf, ("0.7", "1", "1.3")):
        gamma = a/sigma
        s = sigma*mp.mpf("0.95") if a <= 1 else sigma
        vals = []
        for L in (200, 600, 1800, 5400):
            n = mp.floor(s*L)
            logD = gamma*n
            vals.append(logD-L+3*mp.log(L))  # log(D/(q/log^3 q))
        if a <= 1:
            assert vals[-1] < -100 and all(u > v for u, v in zip(vals, vals[1:]))
        else:
            assert vals[-1] > 100 and all(u < v for u, v in zip(vals, vals[1:]))
    print("PASS 12 synthetic comparisons of D_n with q/log(q)^3")


if __name__ == "__main__":
    cancellation()
    saddle()
    scales()
