"""Alfa LXXXVI--LXXXVII. Scalar model tests, including the q to r conversion.
A is synthetic. No numerical evaluation of the actual action (87.1).
"""
from mpmath import mp
from check_alfa_lxxvii_lxxx import B, data

if not __debug__:
    raise RuntimeError("Run without -O")

mp.dps = 55


def run(k, gamma):
    s = 1/gamma
    c = B(k, s, 0, 0)
    a = mp.diff(lambda z: B(k, z, 0, 0), s)
    assert c > 0 and a > 0
    b = k/(2*data(k, s, 0)[3])
    x0 = mp.log(a/(b*mp.expm1(gamma)))/gamma
    xm = mp.log(a/(b*gamma))/gamma
    f = lambda x: a*x-b*mp.exp(gamma*x)
    angle = lambda y: f(mp.ceil(y+x0)-y)
    width = a/gamma*(mp.log(mp.expm1(gamma)/gamma)-1+gamma/mp.expm1(gamma))
    assert x0 < xm < x0+1 and width > 0
    assert abs(width-(f(xm)-f(x0))) < mp.mpf("1e-49")
    assert abs(f(x0)-f(1+x0)) < mp.mpf("1e-49")
    for j in range(129):
        y = mp.mpf(j)/128
        brute = max(f(n-y) for n in range(-32, 33))
        assert abs(angle(y)-brute) < mp.mpf("1e-48")
    A = mp.mpf("0.17")

    def error(T):
        # q = exp(T)*ratio, L+log L = log(q/k). Never form exp(T).
        y = s*(T-2*mp.log(T))
        ratio = 1+c/(k*T)
        for _ in range(8):
            logq = T+mp.log(ratio)
            L = T-mp.log(k*T)
            for _ in range(8):
                L -= (L+mp.log(k*L)-logq)/(1+1/L)

            def score(n):
                sigma = n/L
                v = data(k, sigma, 0)[3]
                return B(k, sigma, 0, 0)+A/L-k*L*mp.exp(gamma*n-logq)/(2*v)

            mid = int(mp.floor(y))
            best, idx = max((score(n), n) for n in range(mid-8, mid+9))
            assert abs(idx-mid) < 8
            ratio = 1/(1-best/(k*L))
        scaled = T*(k*T*(ratio-1)-c)-(c-s*a)*mp.log(T)
        predicted = (c+s*a)*mp.log(k)+c*c/k+A+angle(y)
        return abs(scaled-predicted)

    errors = [error(mp.mpf(10)**j) for j in (4, 6, 8)]
    assert errors[0] > errors[1] > errors[2] and errors[-1] < mp.mpf(".0001")
    print("PASS k, gamma", k, gamma, "width", mp.nstr(width, 10),
          "model errors", [mp.nstr(e, 4) for e in errors])


if __name__ == "__main__":
    for k0, g in ((".25", 3), (".25", 5), (".4", 2), (".4", 5)):
        run(mp.mpf(k0), mp.mpf(g))
