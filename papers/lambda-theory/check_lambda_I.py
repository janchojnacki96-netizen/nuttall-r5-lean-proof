"""LAMBDA_I §5. Python 3, wyłącznie liczby wymierne. Uruchom bez -O."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Uruchom bez opcji -O")


def exp_lower(z):
    """Dolne ograniczenie exp(z) dla wymiernego z > 0."""
    assert z > 0
    return sum(z**i / factorial(i) for i in range(61))


def bounds_n2(q):
    """Współczynniki w h dla R_2(q+h) po wyłączeniu exp(-3q)."""
    d = 2*q - 3
    c = [16 + 36/d] + [36/d * (-2/d)**i for i in range(1, 5)]
    a = [sum(c[i-j]*Q((-3)**j, factorial(j)) for j in range(i+1))
         for i in range(5)]
    v = []
    for k in range(5):
        assert a[0] > 0
        v.append(a[0]/exp_lower(3*q))
        a = [-q*(j+1)*a[j+1] - j*a[j] for j in range(len(a)-1)]
    return v


def main():
    q0 = Q('3.14')
    assert sum(Q(factorial(4), factorial(4-i))*Q(2, 25)**i
               for i in range(5)) < 2
    tail_first = 4*3**4*(8*q0)**4/exp_lower(8*q0)
    ratio = Q(4, 3)**4 * 2**4/exp_lower(7*q0)
    tail = Q('0.002')
    assert ratio < Q(1, 1000)
    assert tail_first / (1-ratio) < tail
    v = bounds_n2(q0)
    assert v[1]+tail < Q('0.025') and v[2]+tail < Q('0.22')
    assert 12*Q('0.025')**2*Q('0.22') < Q('0.002')
    cuts = list(map(Q, ['3.14', '3.3', '3.5', '4']))
    for i, q in enumerate(cuts):
        cap = [Q('14.7'), Q('10.1'), Q('6.4'), Q('2.15')][i]
        floor = [18, 14, 9, 4][i]
        assert bounds_n2(q)[4] < cap
        low = q
        if i+1 < len(cuts):
            b = cuts[i+1]
            d = 2*b-3
            low += b*(6/d**2 + 108/d**3 + 324/d**4)
        assert low >= floor > cap+2*tail
        print(f"q >= {q}, dolna granica marginesu na odcinku = {floor-cap-2*tail}")
    print("OK")


if __name__ == "__main__":
    main()
