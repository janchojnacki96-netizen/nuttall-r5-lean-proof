"""Finite model checks for (188.2). This does not test the contour limit."""
import mpmath as mp
mp.mp.dps = 100


def one(z, b):
    return abs(1+z)**2 - b**2*abs(z)**2


def model(v, w, z, t):
    a = [mp.tanh(v/2), mp.tanh(w/2)]
    def entry(i, j):
        x, y = a[i % 2], a[j % 2]
        return 2*mp.sqrt(x*y)/((x+y) if (i//2 == j//2) else (1+x*y))
    h = mp.matrix(4, 4)
    for i in range(4):
        for j in range(4):
            h[i, j] = entry(i, j)
    beta = mp.tanh(v)
    assert abs(h[0, 2]-beta) < mp.mpf("1e-95")
    assert max(h[0, 1], h[0, 3]) <= 4*mp.sqrt(beta)
    weights = mp.diag([z, t, mp.conj(z), mp.conj(t)])
    return mp.det(mp.eye(4)+h*weights)


count = 0
for k in (3, 6, 12, 21, 32):
    v = mp.mpf(10)**(-k)
    b = mp.tanh(v)
    for w in (mp.mpf(".5"), mp.mpf("1.2")):
        for z in (-1, 1, -1+3j*b, -1+mp.sqrt(b), mp.j):
            for t in (mp.mpf(".0001"), mp.j/2, -mp.cosh(w), 1+mp.j):
                det = model(v, w, z, t)
                err = det-one(z, b)*one(t, mp.tanh(w))
                assert abs(err) <= 500*abs(t)*(b*abs(1+z)+b**2)
                if z in (-1, 1) and abs(t) < mp.mpf(".001"):
                    assert mp.re(det)*z > 0
                count += 1
print("CLXXXVIII: mixed determinant bounds in", count, "finite models")
