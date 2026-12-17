"""Kontrola (131.3), (132.3)–(132.5) z wielomianami i bliskimi węzłami.
Mpmath. Sprawdzamy tożsamości skończone. Test nie szacuje błędu asymptotyki.
"""
from mpmath import mp

mp.dps = 210
T = mp.mpf(10)
xc = mp.mpf("0.3")
s = mp.mpf("0.4")
other = [mp.mpf(r) for r in ("0.22", "0.247", "0.331")]
d0 = 2
degree = 16
A = mp.exp(T * xc)


def W(x):
    return mp.exp((13 + 19j)*(x-xc) + 1j*x*x) * (1+x)


def P(x):
    return ((x-s)/(xc-s))**degree * mp.fprod(
        ((x-t)/(xc-t))**(d0+1) for t in other)


def hermite(fun, nodes):
    # Newton with confluent nodes, via successive derivative matching.
    terms = []

    def result(x):
        factor = mp.mpf(1)
        out = mp.mpc(0)
        for t, coeff in terms:
            out += factor*coeff
            factor *= x-t
        return out

    for t in nodes:
        for d in range(d0+1):
            denom = mp.factorial(d)*mp.fprod(t-z for z, _ in terms if z != t)
            coeff = (mp.diff(fun, t, d)-mp.diff(result, t, d))/denom
            terms.append((t, coeff))
    return result


def group_value(fun, hs, coeff):
    def at(y):
        return fun(xc + mp.log1p(y)/T)
    return mp.fsum(coeff[j][d]*(-1)**d * mp.diff(at, h, d)/A**d
                   for j, h in enumerate(hs) for d in range(d0+1))


tests = 0
for sep in ("1e-2", "1e-6", "1e-12"):
    hs = [mp.mpf(sep)*n for n in (0, 1, 3)]
    nodes = [xc+mp.log1p(h)/T for h in hs]
    for coeff in ([[1, 2, -3], [-3, 5, 2], [2, -4, 1]],
                  [[2, 0, 0], [-3, 0, 0], [1, 0, 0]]):
        for l in range(9):
            b = mp.fsum(coeff[j][d]/A**d * (-h)**(l-d)/mp.factorial(l-d)
                        for j, h in enumerate(hs)
                        for d in range(min(l, d0)+1))
            if coeff[0][0] == 2 and l < 2:
                assert abs(b) < mp.mpf("1e-200")

            def target(x):
                return (-mp.expm1(T*(x-xc)))**l / (mp.factorial(l)*W(x)*P(x))

            H = hermite(target, nodes)

            def integrand(x):
                return W(x)*P(x)*H(x)

            val = group_value(integrand, hs, coeff)
            assert abs(val-b) < mp.mpf("1e-135"), (sep, l, mp.nstr(val-b))
            for z in other:
                for d in range(d0+1):
                    assert abs(mp.diff(integrand, z, d)) < mp.mpf("1e-145")
            tests += 1
# Verify the sign and A^{-d} normalisation independently on actual exponentials.
for val in ("0.1", "1", "2"):
    Y = mp.mpf(val)
    coeff = [[1, 2, -3], [-3, 5, 2], [2, -4, 1]]
    lhs = group_value(lambda x: mp.exp(-mp.exp(T*x)*Y), hs, coeff)
    rhs = mp.fsum(mp.polyval(row[::-1], Y)*mp.exp(-A*(1+h)*Y)
                  for row, h in zip(coeff, hs))
    assert abs(lhs-rhs) < mp.mpf("1e-175")
print("PASS", tests, "moments,", tests*len(other)*(d0+1),
      "zero conditions and 3 exponential identities")
