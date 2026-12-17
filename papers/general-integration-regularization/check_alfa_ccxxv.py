"""Local calculations in CCXXV–VII. No asymptotic or determinant certificate."""
from math import log
import mpmath as mp
from check_alfa_ccxxiv import finite, peak, profile


def check_contours():
    mp.mp.dps = 68
    q = mp.mpf(10)**12
    T = mp.log(q)
    R = q/T
    k, s, theta = mp.mpf(1)/4, mp.mpf(1)/6, mp.mpf("0.015")
    L = mp.lambertw(q/(k*(1-theta)))
    eps = 1/(k*L*(1-theta))
    x0 = s*mp.log(q+mp.mpf(".5"))/T
    d1, d2 = 1-mp.j/4, -1+mp.j
    root = mp.sqrt(R)

    def y(x, u):
        return ((1+(u-T*x)/L)**4-theta)/(1-theta)

    def dy(x, u):
        return eps*(1+(u-T*x)/L)**3

    def wc(a):
        return 2*mp.j/mp.sqrt(a*(2-a))

    def action(w):
        return 2*mp.j*mp.asin(2*mp.j/w)+w*(mp.sqrt(1+4/w**2)-1)

    def centre(x):
        def eq(u):
            return wc(y(x, u))*dy(x, u)/eps-mp.exp(u)
        return mp.findroot(eq, mp.log(wc(y(x, 0))*dy(x, 0)/eps))

    u0 = centre(x0)
    w0 = wc(y(x0, u0))
    assert abs(mp.diff(action, w0)+y(x0, u0)) < mp.mpf("1e-58")
    nodes, weights = mp.gauss_quadrature(56, "legendre")

    def segment(f, a, b):
        return (b-a)/2*mp.fsum(w*f((b+a+(b-a)*t)/2)
                               for w, t in zip(weights, nodes))

    residuals, identities = [], []
    for sign in (-1, 1):
        for ratio in (mp.mpf(".7")/root, mp.mpf(".01")):
            lam = s*mp.log(1+sign*mp.j*ratio)
            x1 = x0+lam/T
            u1 = centre(x1)
            shift = root*(u0+lam-u1)/d1
            base = action(wc(y(x1, u1)))+wc(y(x1, u1))*y(x1, u1)-eps*mp.exp(u1)
            for t2 in (0, mp.mpf(".4")/mp.sqrt(q)):
                for t in (-2, 0, mp.mpc("1.2", ".2")):
                    u = u0+d1*t/root
                    v = u1+d1*(t+shift)/root
                    a = y(x0, u)
                    w = wc(a)+d2*t2
                    identities.extend((abs(a-y(x1, v)), abs(dy(x0, u)-dy(x1, v)),
                                       abs((w-wc(y(x1, v)))/d2-t2)))
                if ratio > mp.mpf(".001"):
                    continue

                def density(x, u, extra):
                    a = y(x, u)
                    w = wc(a)+d2*t2
                    test = (1+w*w/8)*mp.exp(w/7)
                    return test*dy(x, u)*mp.exp(q*(
                        action(w)+w*a-eps*mp.exp(u+extra)-base))

                def old(t):
                    return density(x0, u0+d1*t/root, lam)

                def new(t):
                    return density(x1, u1+d1*t/root, 0)

                original = segment(old, -3, 3)
                straight = segment(new, -3, 3)
                edges = segment(new, 3, 3+shift)-segment(new, -3, -3+shift)
                assert abs(edges) > mp.mpf("1e-15") and abs(original) > mp.mpf(".001")
                residuals.append(abs(original-straight-edges)/abs(original))

    for qp, tp in ((q, theta+mp.mpc(".012", ".007")/T),
                   (q+mp.mpf(".5"), theta-1/q)):
        Lp = mp.lambertw(qp/(k*(1-tp)))
        ep = 1/(k*Lp*(1-tp))
        sigma = Lp**4*(1-tp)/(L**4*(1-theta))
        tau = (tp*Lp**4-theta*L**4)/(L**4*(1-theta))
        for x in (x0, x0-mp.mpf(".002")):
            u = centre(x)+d1/100
            a = y(x, u)
            w = wc(a)+d2/1000
            ap, wp = (a-tau)/sigma, sigma*q*w/qp
            up = Lp*((tp+(1-tp)*ap)**k-1)+T*x
            identities.extend((abs(L+u-Lp-up), abs(qp*wp*ap-q*w*(a-tau))/q,
                               abs(qp*ep*mp.exp(up)/(q*eps*mp.exp(u))-1)))
            log_ratio = qp*(action(wp)+wp*ap-ep*mp.exp(up))-q*(
                action(w)+w*a-eps*mp.exp(u))
            identities.append(abs(log_ratio-(qp*action(wp)-q*action(w)-q*tau*w))/q)
    print("identities", len(identities), "max", mp.nstr(max(identities), 5))
    print("contours", len(residuals), "max relative error", mp.nstr(max(residuals), 5))
    assert max(identities) < mp.mpf("1e-57")
    assert max(residuals) < mp.mpf("1e-25")


def check_costs():
    # Compute logarithms only. These are formal scales, not feasible matrix sizes.
    s, beta, A, K, C = 1/6, .125, 6, 8, 3
    assert A*beta/s > 4 and K*log(1/(2*beta)) > 2*C+2
    for T in (1.e5, 1.e6, 1.e7, 1.e8):
        W = log(T)
        xi = A*W/T
        assert xi < .004 and 1/T < 2*beta*xi
        assert T-1.5*T*xi/s > T/2
        # The cost of the product divided by xi*R, using 2T per zero.
        assert 2*T**(2-A*beta/s)/xi < .001
        assert K*xi*log(.1/xi) <= K*A*W**2/T
    print("interpolation scales", 4)


def check_positions():
    # Rounding n to s*log(ceil(exp(n/s))) changes u by <= s*exp(-n/s).
    for s in (mp.mpf(1)/6, mp.mpf(1)/10):
        for n in range(2, 11):
            u = s*mp.log(mp.ceil(mp.exp(n/s)))
            assert -mp.mpf("1e-60") <= u-n <= s*mp.exp(-n/s)+mp.mpf("1e-60")
    count = 0
    for k, s, mid in ((.25, 1/6, .25), (.45, .1, .6)):
        base = max(0, profile(k, s))
        for b in (mid, peak(k)):
            target = profile(k, b)
            assert target > base
            for T in (20000, 80000):
                # Leading log positions, with exponential penalties evaluated in log scale.
                value = max(base, finite(k, T, range(1, T), 1/b))
                assert 0 <= target-value+1.e-12 < .0015
                print("profile", k, s, T, base, target, value)
                count += 1
    print("rounded positions", 18, "profile checks", count)


if __name__ == "__main__":
    check_contours()
    check_costs()
    check_positions()
    print("PASS")
