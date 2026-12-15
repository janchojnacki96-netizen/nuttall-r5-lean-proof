"""Etap 94. Test wymierny redukcji wyznacznika i wyboru poziomu.

Używamy z = lambda*w_A, L0 = L/w_A, v0 = v/w_A.
Model liniowy L0 ma stałe przyrosty jak w §§6 i 7.
To test algebry i wyboru znaku, nie test asymptotyki całki.
Wymagany jedynie Python 3.9 lub nowszy.
"""
from fractions import Fraction as Q
from itertools import product

I = tuple(range(3))
E = ((2, 1, -3), (0, 4, -1), (2, -2, 3))


def det(a):
    return sum(a[0][j] * (a[1][(j + 1) % 3] * a[2][(j + 2) % 3]
                        - a[1][(j + 2) % 3] * a[2][(j + 1) % 3])
               for j in I)


def inverse(a):
    d = det(a)
    return [[(a[(j + 1) % 3][(i + 1) % 3] * a[(j + 2) % 3][(i + 2) % 3]
              - a[(j + 1) % 3][(i + 2) % 3] * a[(j + 2) % 3][(i + 1) % 3]) / d
             for j in I] for i in I]


def coefficients(A, parity):
    """S+ME jest niesymetryczna, pozostałe współrzędne są niezmienione."""
    sign = (-1)**parity
    H = [[((sign * (-1)**i) if i == j else 0) + Q(E[i][j], A**12)
          for j in I] for i in I]
    assert -sign * det(H) > 0
    P = inverse(H)
    b = (Q(1), Q(3, A), Q(1, A**2))
    v = (Q(0), Q(2, A), Q(-1, A**2))

    def bilinear(f, g):
        return sum(f[i] * P[i][j] * g[j] for i, j in product(I, repeat=2))

    U, V1, V2, Z = (bilinear(f, g) for f, g in product((b, v), repeat=2))
    assert V1 != V2
    assert abs(U - sign) <= Q(10, A**2)
    assert abs(V1) + abs(V2) <= Q(13, A**2)
    assert abs(Z) <= Q(5, A**2)

    def test(z, L0):
        G = [[H[i][j] + z * (L0 * b[i] * b[j] + b[i] * v[j] + v[i] * b[j])
              for j in I] for i in I]
        reduced = 1 + z * (L0 * U + V1 + V2) + z**2 * (V1 * V2 - U * Z)
        assert det(G) == det(H) * reduced
        return reduced < 0

    return test


def run(root):
    A = root**2
    tests = [coefficients(A, p) for p in (0, 1)]
    cases = 0
    checks = 0
    max_j = 0
    required_neighbor = 0
    z_values = (root, 10 * root, A // 3, A, 3 * A, A * root // 10, A * root)
    offsets = (0, Q(1, 100), Q(-1, 100), Q(2, 3), Q(-2, 3),
               Q(3, 4*A), Q(-3, 4*A), -100, 100)
    for z, Lc, n, slope in product(z_values, offsets, (0, 1), (-1, 1)):
        cases += 1

        def bad(h, j):
            nonlocal checks
            checks += 1
            L0 = Lc + slope * (Q(2*h, 3) - Q(3*j, 2*A))
            return tests[(n-j) % 2](Q(z) * Q(A)**h, L0)

        J = 12 * root
        # Jeden poziom i dwa końce odcinka wraz z sąsiadami.
        assert any(bad(0, j) for j in (0, 1, J-1, J))
        # Przy stałym budżecie j wystarcza najwyżej jeden dodatkowy poziom.
        if z > 16*A:
            levels = (0, -1)
            candidates = range(2)
        elif 16*z < A:
            levels = (0, 1)
            candidates = range(2)
        else:
            levels = (0,)
            candidates = range(64)
        witness = next(((h, j) for h in levels for j in candidates if bad(h, j)), None)
        assert witness is not None, (z, Lc, n, slope)
        h, j = witness
        required_neighbor += int(h != 0)
        max_j = max(max_j, j)
    print(f"A={A:8}   przypadki={cases}   wyznaczniki={checks}"
          f"   trafienia na sąsiednim poziomie={required_neighbor}"
          f"   maksymalne j w drugim teście={max_j}")
    return cases, checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Uruchom bez opcji -O, aby sprawdzić asercje.")
    print("Test wymierny modelu liniowego, dokładna arytmetyka fractions.Fraction")
    totals = [run(t) for t in (400, 900, 2000, 10000)]
    print("OK. Przypadki:", sum(t[0] for t in totals),
          "  sprawdzenia tożsamości wyznaczników:", sum(t[1] for t in totals))
