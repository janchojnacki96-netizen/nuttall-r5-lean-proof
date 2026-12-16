"""Directed integer checks of signs for exp(-exp(t^(3/2))).

Run alongside verify_alfa_xxxiv_r101.py. mpmath only proposes a
triangular congruence. Its accuracy is not a premise of the proof.
"""
import mpmath as mp
import verify_alfa_xxxiv_r101 as v

if not __debug__:
    raise RuntimeError("Run without -O")

CASES = [(51, 102), (101, 205), (109, 222), (131, 267), (151, 308)]
v.N = 480
v.S = 10**480
S = v.S


def proposal(a, r, m):
    # Reverse the moment sequence. Orthogonalize monic powers via
    # their three-term recurrence for the midpoint linear functional.
    mp.mp.dps = 265
    h = [mp.mpf(sum(a[m-j])) / (2*S) for j in range(2*r-1)]
    p, prev, last = [mp.mpf(1)], [], None
    rows = []
    for j in range(r):
        def moment(d):
            return mp.fdot(p, h[d:d+len(p)])
        norm = moment(j)
        scale = S / mp.sqrt(abs(norm))
        rows.append([int(mp.nint(c*scale)) for c in p])
        if j+1 < r:
            alpha = moment(j+1)/norm + (p[-2] if j else 0)
            nxt = [mp.mpf(0)] + p
            for i, t in enumerate(p):
                nxt[i] -= alpha*t
            for i, t in enumerate(prev):
                nxt[i] -= (norm/last)*t
            p, prev, last = nxt, p, norm
    return rows


def dot(b, a):
    # Exact Integer x Interval product, no removal of scale factors.
    lo = hi = 0
    for z, (l, h) in zip(b, a):
        if z < 0:
            l, h = h, l
        lo += z*l
        hi += z*h
    return lo, hi


def check(a, r, m):
    assert 2*r-2 <= m < len(a) and m <= 308
    rows = proposal(a, r, m)
    assert all(len(b) == i+1 and b[i] != 0 for i,b in enumerate(rows))
    mat = [[a[m-i-j] for j in range(r)] for i in range(r)]
    signs = []
    margins = []
    for i, b in enumerate(rows):
        left = [dot(b, col) for col in mat]
        row = [dot(c, left) for c in rows]
        lo, hi = row[i]
        radius = sum(max(abs(l),abs(h)) for j,(l,h) in enumerate(row) if i != j)
        margin = max(lo, -hi) - radius
        if margin <= 0:
            print("failed at", r, m, i, flush=True)
        assert margin > 0
        margins.append(margin)
        signs.append(1 if lo > 0 else -1)
    signed = (-1)**(r*(r-1)//2 + signs.count(-1))
    print("r =", r, "m =", m, "negative pivots =", signs.count(-1),
          "min margin (floor, /1000) =", min(margins)*1000//S**3,
          "signed determinant =", signed, flush=True)
    assert signed == -1


if __name__ == "__main__":
    v.M = max(m for _, m in CASES)
    a = v.enclosures()
    for r, m in CASES:
        check(a, r, m)
        print("m_f(%d) >= %d" % (r, m+1), flush=True)
