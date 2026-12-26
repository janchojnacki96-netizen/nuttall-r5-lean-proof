"""Integer bounds for Lambda G6, Python 3.11+, no optional packages."""
from functools import lru_cache
from fractions import Fraction
import sys


# https://www.lmfdb.org/zeros/zeta/list?N=1&limit=200
# q_j=floor(400*gamma_j^2) using the first 24 fractional digits.
# Bounds q_j-1 <= 100*a_j <= q_j+1 include data and truncation errors.
q = [
    79916, 176770, 250217, 370269, 433887, 565088, 669736, 750894, 921797, 990973,
    1122341, 1274471, 1408828, 1480202, 1695857, 1799880, 1934680, 2077470, 2292480, 2380530,
    2517767, 2749652, 2872041, 3057271, 3154823, 3421900, 3583550, 3676471, 3907041, 4106122,
    4303594, 4447596, 4594044, 4931023, 5006375, 5227645, 5403456, 5644500, 5892282, 6046369,
    6175902, 6504201, 6716256, 6873592, 7128658, 7263726, 7630416, 7810483, 7966360, 8192400,
    8526514, 8693388, 9006423, 9111373, 9366622, 9748496, 9934800, 10093327, 10392752, 10631604,
    10961008, 11180254, 11437182, 11548031, 12028624, 12215610, 12452631, 12727399, 12947976, 13279767,
    13671427, 13778763, 14021867, 14351392, 14749694, 14911912, 15251430, 15504139, 15684025, 16203000,
    16401462, 16677368, 16874792, 17290004, 17568925, 17925208, 18206933, 18412173, 18691707, 19196244,
    19486030, 19612622, 20071654, 20246998, 20688205, 21038259, 21390659, 21527230, 21845042, 22377484,
    22613795, 22954730, 23241878, 23585256, 23828241, 24430676, 24621838, 24914810, 25203401, 25617767,
    26072513, 26292428, 26751743, 27013882, 27207716, 27788479, 28208389, 28433417, 28712861, 29153617,
    29483608, 29912063, 30379386, 30570294, 30969390, 31187589, 31914616, 32083430, 32452610, 32871289,
    33157309, 33542596, 34069703, 34470621, 34801827, 34945419, 35516659, 35961688, 36396926, 36650128,
    37176913, 37388067, 37753527, 38467151, 38729498, 39044452, 39434703, 39809945, 40382162, 40666920,
    41257532, 41510846, 41852352, 42214352, 42887803, 43305104, 43547656, 43950129, 44527695, 44678891,
    45384972, 45789580, 46201442, 46523929, 46800615, 47516675, 47982738, 48239325, 48808740, 49114424,
    49527433, 49981761, 50699405, 51022821, 51252049, 51766227, 52212001, 52803862, 53212946, 53644699,
    54167708, 54455083, 54775073, 55670080, 55909977, 56498046, 56647928, 57285728, 57721390, 58212159,
    58811576, 59276484, 59555577, 59976626, 60480524, 61295146, 61542482, 61914155, 62594322, 62847429,
]
U, S = 100, 10**10
N = len(q)
lo = [x-1 for x in q]
hi = [x+1 for x in q]
assert N == 200 and all(hi[i] < lo[i+1] for i in range(N-1))
L = lo[-1]-U


def check_table(file):
    rows = open(file, encoding="utf-8").read().splitlines()
    assert len(rows) == N
    for j, line in enumerate(rows):
        i, gamma = line.split()
        assert int(i) == j+1
        g = Fraction(gamma)
        err = Fraction(1, 10**28)
        assert g > err
        assert lo[j] <= 4*U*(g-err)**2 <= 4*U*(g+err)**2 <= hi[j]
    print("All 200 enclosures checked against the supplied table", file=sys.stderr)


def ceildiv(x, y):
    assert y > 0
    return -((-x)//y)


def smalllog(a, b):
    # floor each summand of 2*S*atanh(a/b), 0 <= a/b <= 1/3.
    num, den = a, b
    acc = 0
    for j in range(12):
        acc += 2*S*num//((2*j+1)*den)
        num *= a*a
        den *= b*b
    return acc


LOG2 = smalllog(1, 3)
assert 2*S*9 < 8*25*3**25  # scaled series remainder < 1

@lru_cache(maxsize=400000)
def low(x):
    assert x > 0
    h = x.bit_length()-1
    return h*LOG2 + smalllog(x-2**h, x+2**h)


def up(x):
    return low(x)+13*x.bit_length()


# gamma_E < 0.577216; pi > 3.14159
assert (2*S + 577216*S//10**6 - low(1256636) + up(10**5)) < 8*5775*S//10**6
tau = 5775*S//10**6 - sum((U*S)//(U+x) for x in hi)
assert tau > 0


def thresholds(n, step):
    # Select a vertical line and a circle in the same gap.
    b = hi[n-1] + (lo[n]-hi[n-1])*step//20
    assert hi[n-1] < b < lo[n] and b < L
    # Up through index 400, a_l <= 4*1000^2. No unknown non-real
    # zero at height <= 1000 by Platt. See Lambda G6, section 2.
    H = 4*1000**2*U
    assert b < H and (H-U-b)**2 > 4*U*H
    vertical, discrete = 0, n
    for i in range(n):
        # Upper log bounds scaled by S, using the same units throughout.
        tail_log = up(L-lo[i]+2*U)-low(L-b)
        common = up(n) - low(b-hi[i]) + ceildiv(tau*(L+5*U)*tail_log, U*S)
        for j in range(n, N):
            common += up(hi[j]-lo[i]) - low(lo[j]-b)
        line, circle = common, common
        # Pair a numerator factor with the closest still unused denominator.
        l = n
        for k in range(n-1, -1, -1):
            if k == i:
                continue
            sep = low(abs(q[k]-q[i])-2)
            if l < N:
                # The denominator at y=0 is already included in common.
                line += up(max(b-lo[k], hi[l]-b)) - sep
                circle += max(up(b-lo[k]), up(b+hi[k]) + up(hi[l]-b) - low(b+lo[l])) - sep
            else:
                line += up(max(b-lo[k], H-b)) - sep
                circle += up(b+hi[k])-sep
            l += 1
        assert l == 2*n-1
        width = max(b-lo[i], (hi[l] if l < N else H)-b)
        line += up(width)-low(2)
        vertical = max(vertical, 1 + (line*U*10**6)//(S*(b-hi[i])))
        circle += up(b)
        slope = low(b)-up(hi[i])
        assert slope > 0
        discrete = max(discrete, 1 + circle//slope - n)
    return vertical, discrete


def verify_sample():
    # Bound residue C1 = 1/F'(-a1) and K(1/50).
    gl = (2*S + 577215*S//10**6 - up(1256640) + low(10**5))//8
    gu = ceildiv(2*S + 577216*S//10**6 - low(1256636) + up(10**5), 8)
    tl = gl - sum(ceildiv(U*S, U+x) for x in lo)
    tu = gu - sum(U*S//(U+x) for x in hi)
    assert 0 < tl < tu
    rl = low(lo[0])-up(U) + lo[0]*tl//U
    ru = up(hi[0])-low(U) + ceildiv(hi[0]*tu*(L+5*U), U*(L-hi[0]))
    for j in range(1,N):
        rl += low(hi[j])-up(hi[j]-lo[0])
        ru += up(lo[j])-low(lo[j]-hi[0])
    assert up(40633) < rl and ru < low(40682)
    v, _ = thresholds(1,19)
    b = hi[0] + (lo[1]-hi[0])*19//20
    assert (20000-v)*(b-hi[0])*S > U*10**6*up(10**5)
    lower = rl - ceildiv(hi[0]*S, 50*U) + low(99999)-up(100000)
    upper = ru - lo[0]*S//(50*U) + up(100001)-low(100000)
    assert up(4649)-low(10**6) < lower
    assert upper < low(4657)-up(10**6)
    print("0.004649 < K(1/50) < 0.004657", file=sys.stderr)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    if len(sys.argv) > 1:
        check_table(sys.argv[1])
    verify_sample()
    print("n K_threshold_millionths D_threshold")
    results = []
    for n in range(1, N):
        vals = [thresholds(n, k) for k in (10, 15, 17, 18, 19)]
        best = min(t for t,_ in vals), min(r for _,r in vals)
        print(n, *best)
        results.append(best)
    for n,t,r in [(1,4615,8), (10,16621,158), (25,18550,455),
                  (50,26342,944), (100,32333,2799),
                  (150,147731,10291), (199,493974,218313)]:
        assert tuple(map(max, zip(*results[:n]))) == (t,r)
    print("All stated bounds passed.", file=sys.stderr)
