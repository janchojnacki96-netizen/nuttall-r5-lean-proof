"""Exact finite checks for the stage 67 identities. Run with Python 3 and SymPy."""
from functools import lru_cache
from itertools import combinations
from math import factorial
from sympy import Matrix, Rational as R, Symbol, Poly, cancel, diag, eye, zeros
import sympy

x, z = Symbol("X"), Symbol("z")


def test(n, h, mixed):
    M = 2*n
    assert 3*h <= n
    offset = 2*n + 4
    eps = R(1, 10**(5*n+6)) if mixed else 0

    @lru_cache(None)
    def v(l):
        u = l+offset
        assert u >= 0
        return (R(3)**u + eps*R(5)**u)/factorial(u)

    @lru_cache(None)
    def qp(L, j):
        if j == 0:
            return (R(1),), v(L)
        prev, pp = qp(L, j-1)
        # Monic polynomial from moments, by orthogonal projection.
        y = [0]+list(prev)
        for k in range(max(j-2, 0), j):
            c, p = qp(L, k)
            coeff = sum(prev[i]*c[b]*v(L-i-1-b)
                        for i in range(j) for b in range(k+1))/((-1)**k*p)
            for i, t in enumerate(c):
                y[i] -= coeff*t
        p = (-1)**j*sum(t*v(L-j-i) for i, t in enumerate(y))
        assert p > 0
        return tuple(y), p

    def pol(L, j):
        return Poly.from_list(qp(L, j)[0][::-1], x).as_expr()

    def P(L, j):
        return qp(L, j)[1]

    def s(a, b):
        return -qp(a+b, a)[0][-2] if a else R(0)

    def lam(L, j):
        return P(L, j)/P(L-1, j-1)

    def y(L, j):
        return P(L-1, j-1)/P(L, j-1)

    @lru_cache(None)
    def jac(q):
        J = zeros(q)
        for j in range(q):
            J[j, j] = s(j+1, 2*q-j-1)-s(j, 2*q-j)
            if j:
                J[j, j-1] = 1
                J[j-1, j] = -P(2*q, j)/P(2*q, j-1)
        return J

    def gf(q):
        J = jac(q)
        T = eye(q)-z*J
        D = T.det(method="domain-ge")
        N = v(2*q)*T[1:, 1:].det(method="domain-ge")
        assert Poly(D, z) == Poly.from_list(qp(2*q, q)[0], z)
        return N, D

    def entries(q, count):
        J = jac(q)
        col = eye(q)[:, 0]
        vals = []
        for k in range(count):
            vals.append(v(2*q)*col[0])
            col = J*col
        return vals

    lastN, lastD = 0, 1
    e = 0
    for q in range(1, n+1):
        a = entries(q, 2*q+1)
        assert a[:2*q] == [v(2*q-k) for k in range(2*q)]
        err = v(0)-a[2*q]
        assert err == (-1)**q*P(2*q, q)
        N, D = gf(q)
        top = (N-(v(2*q)+v(2*q-1)*z)*D)*lastD-z**2*lastN*D
        assert cancel(top - (v(0)-err if q == 1 else e-err)*z**(2*q)) == 0
        lastN, lastD, e = N, D, err

    count = 0
    for L in range(M-h+1, M+1):
        for j in range(n-2*h+1, n+1):
            q = pol(L, j)
            assert (q-pol(L-1, j)+lam(L, j)*pol(L-1, j-1)).expand() == 0
            assert (q-x*pol(L-1, j-1)+y(L, j)*pol(L, j-1)).expand() == 0
            count += 1
    layers = 0
    for a in range(n-2*h, n+1):
        b = M-h-a
        d = a-b
        law = [R(1)]
        for ell in range(d):
            nxt = [R(0)]*(ell+2)
            total = 0
            for i, prob in enumerate(law):
                u, t = a-i, b+ell-i
                L = u+t
                assert prob == R(1, ell+1)
                assert lam(L,u) == s(u,t)-s(u,t-1)
                assert y(L+1,u+1) == s(u+1,t)-s(u,t)
                total += lam(L,u)+y(L+1,u+1)
                nxt[i+1] += prob*R(i+1,ell+2)
                nxt[i] += prob*R(ell+1-i,ell+2)
            law = nxt
            assert law == [R(1,ell+2)]*(ell+2)
            assert total == s(a+1,b+ell)-s(a-ell,b-1)
            layers += 1

    U = eye(h+1)
    for ell in range(h):
        step = eye(h+1+ell).row_join(zeros(h+1+ell, 1))
        for i in range(h+1+ell):
            step[i, i+1] = -lam(M-ell,n-i)
        U = U*step
    norms = diag(*[(-1)**(n-i)*P(M-h, n-i) for i in range(2*h+1)])
    Q = Matrix([list(qp(M, n-i)[0])+[0]*i for i in range(h+1)])
    V = Matrix(n+1, n+1, lambda i,j: v(M-h-i-j))
    H = Q*V*Q.T
    assert H == U*norms*U.T
    vals = entries(n, M+h+1)
    W = Matrix(n+1, n+1, lambda i,j: vals[h+i+j])
    H0 = Q*W*Q.T
    Jp = jac(n)**h
    assert H0 == Matrix(h+1, h+1, lambda i,j:
        (-1)**(n-i)*P(M,n-i)*Jp[n-i,n-j] if i and j else 0)
    E = H-H0
    C = Q[:, ::-1][:,:h+1]
    T = Matrix(h+1, h+1, lambda i,j:
        v(i+j-h)-vals[M+h-i-j] if i+j<=h else 0)
    assert E == C*T*C.T
    A = R(7, 2)
    B = diag(*[A**i for i in range(h+1)])
    scaled = B*E*B/A**h
    assert (B*C.inv()*B.inv())*scaled*(B*C.inv()*B.inv()).T == B*T*B/A**h
    tested = nz = 0
    for size in range(1, h+2):
        for I in combinations(range(h+1), size):
            for K in combinations(range(h+1), size):
                m = E.extract(I,K).det()
                m1 = scaled.extract(I,K).det()
                exponent = sum(I)+sum(K)-h*size
                assert m1 == A**exponent*m and abs(m1)<=abs(m)
                if m:
                    assert exponent <= 0
                    nz += 1
                tested += 1
    print(f"n={n} h={h} mixed={mixed} rational_steps={n} shift_pairs={count} "
          f"layers={layers} minors={tested} nonzero={nz} OK", flush=True)


if __name__ == "__main__":
    print("SymPy", sympy.__version__)
    for args in [(6,2,False), (9,3,True), (12,4,False), (12,4,True), (15,5,False)]:
        test(*args)
    print("Exact algebra checks passed. No verification of analytic estimates.")
