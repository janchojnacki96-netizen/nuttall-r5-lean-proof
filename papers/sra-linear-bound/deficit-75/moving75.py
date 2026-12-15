"""Exact finite checks of moving Padé formulae for the polynomial kernel.

The model is S(t)=(2-t)^12/12! on [0,2], zero beyond 2.  All computations
use natural monic polynomials and rational arithmetic.  Derivatives always
refer to time.  The indeterminate z is retained symbolically.
"""
from math import factorial
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mat as Matrix

if not __debug__:
    raise SystemExit("Run Python without -O")

z = Poly([0, 1])


def reversed_monic(p, n):
    return Poly([p[n-i] for i in range(n+1)])


def check(n, m, t):
    # The complete series of actual moments is a polynomial here.
    a = Poly([(2-t)**j / factorial(j) for j in range(m+12, -1, -1)])
    da = -a.right_shift(1)

    def monic(k):
        if k == 0:
            return Poly([1]), Poly()
        def hankel(b):
            gram = Matrix([[b[i+j] for j in range(k)] for i in range(k)])
            rhs = Matrix([[-b[i+k]] for i in range(k)])
            return gram, rhs
        g, b = hankel(a)
        dg, db = hankel(da)
        c = g.solve(b)
        dc = g.solve(db-dg*c)
        return Poly(c.entries()+[1]), Poly(dc.entries())

    q, dq = monic(n)
    qp, _ = monic(n-1)
    chi = reversed_monic(q, n)
    dchi = reversed_monic(dq, n)
    prev = reversed_monic(qp, n-1)

    # sum_j L(X^j f) z^j, independently of the recurrence
    def series(f, moments):
        return sum((c*moments.right_shift(i) for i, c in enumerate(f)), Poly())

    Y = series(q*q,a)
    dY = series(q*q,da) + 2*series(q*dq,a)
    B = -Y[0]/series(qp*qp,a)[0]
    assert B>0 and dq == -B*qp
    Rnum = 2*dchi
    assert Rnum == -2*B*z*prev
    assert (z*dY+Y-Y[0])*chi == z*Rnum*Y

    # Numerator of W, with denominator chi. Compute the jets by
    # reducing X^i mod Q_n and differentiate that reduction directly.
    v, dv = Poly([1]), Poly()
    M, dM = [], []
    for _ in range(n):
        M.append(series(v,a)[0])
        dM.append(series(dv,a)[0]+series(v,da)[0])
        v, dv = z*v, z*dv
        dv -= dv[n]*q + v[n]*dq
        v -= v[n]*q
    W = (Poly(M)*chi).truncate(n)
    dW = (Poly(dM)*chi+Poly(M)*dchi).truncate(n)
    assert a*chi**2-W*chi == z**(2*n)*Y
    residual = z*(dW*chi-W*dchi)+(W-a[0]*chi)*chi
    assert residual == -z**(2*n)*Y[0]

    # Powers of the multiplication matrix in the monomial basis.
    # The top coefficient and the vector X^{n-1} give its bottom-right
    # resolvent entry. Its cofactor is chi_{n-1} only in the monic
    # orthogonal basis, so start with Q_{n-1} instead.
    v = qp
    entries = []
    for _ in range(n+12):
        entries.append(v[n-1])
        v = (z*v) % q
    assert (Poly(entries)*chi).truncate(len(entries)) == prev

    count = 0
    for s in (1, 2, 3, 5, 8, 12):
        y = Y.truncate(s)
        dy = dY.truncate(s)
        # R = Rnum/chi. Tail = z^(1-s) [R y]_{>=s}.
        low = Poly([-2*B*sum(y[j]*entries[i-1-j] for j in range(i))
                    for i in range(s)])
        excess = Rnum*y-chi*low
        assert excess.truncate(s).is_zero()
        tail = excess.right_shift(s-1)
        # Independent check via sum_j y_j J^(s-j-1) (I-zJ)^(-1).
        resolvent = Poly([sum(y[j]*entries[s-1-j+i] for j in range(s))
                          for i in range(n)])
        assert tail == -2*B*z*(chi*resolvent).truncate(n)
        # Wtilde = (chi W + z^(2n) y)/chi^2. Clear z and chi^3.
        num = chi*W+z**(2*n)*y
        dnum = dchi*W+chi*dW+z**(2*n)*dy
        lhs = z*(dnum*chi-2*num*dchi)+(num-a[0]*chi**2)*chi
        rhs = -z**(2*n+s)*(Y[s]*chi+tail)
        assert lhs == rhs
        count += 1
    return count


if __name__ == "__main__":
    cases = 0
    tests = 0
    for t in (Q(0), Q(1,3), Q(7,4)):
        for n in range(1,13):
            for l in range(min(7,n)+1):
                tests += check(n, 2*n-l, t)
                cases += 1
    print("Rational polynomial model, t = 0, 1/3, 7/4")
    print("Moving W, Y, chi and exact Pade residual:", cases, "cases")
    print("Truncation orders s = 1, 2, 3, 5, 8, 12")
    print("Resolvent tail and moving Wtilde residual:", tests, "cases")
    print("All identities verified after clearing denominators in Q[z].")
