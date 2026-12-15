"""Stage 97. Exact identities and finite numerical checks of the scalar model.

The script tests the reduction and a numerical implementation of the extrema
test. It does not evaluate Sra coefficients or certify the asymptotic errors.
Run with standard Python 3, SymPy and mpmath.
"""
import mpmath as mp
import sympy as sp

if not __debug__:
    raise SystemExit("Run without -O")


def exact():
    g, U, Z, V, L, y, j = sp.symbols("g U Z V L y j", positive=True)
    dg = g**2/(1+g**2)**2
    xi = g**2/(1+g**2)
    A = g**(2*j)/(1+g**2)
    B = g*sp.diff(A,g)/2
    C = g*sp.diff(B,g)/2
    assert sp.simplify(B-A*(j-xi)) == 0
    assert sp.simplify(C-A*((j-xi)**2-dg)) == 0
    # y incorporates the sign of the truncated diagonal and exp(-t).
    M = sp.eye(2)+y*sp.Matrix([[L,V],[V,0]])*sp.Matrix([[A,B],[B,C]])
    model = 1+y*A*(L+2*V*(j-xi))+dg*(A*y*V)**2
    assert sp.simplify(M.det()-model) == 0
    print("Geometric sums and rank-two determinant: exact")

    Ustar = (1+g**2)/g**2
    R0 = 1+U*Z+dg*U**2
    R1 = 1-g**2*U*(Z+2)+dg*g**4*U**2
    for sign in (-1,1):
        assert sp.simplify(R0.subs(U,sign*Ustar)-Ustar*(1+sign*Z)) == 0
        assert sp.simplify(R1.subs(U,sign*Ustar)
                           -(1+g**2)*(1-sign*(Z+2))) == 0
    print("Both exact transition identities at positive and negative Ustar")


def coefficients(q, j, g, L0, L1, V):
    tau = (-1)**(q-j)*g**(2*j)/(1+g**2)
    xi = g**2/(1+g**2)
    dg = g**2/(1+g**2)**2
    return (tau*(L0+2*V*(j-xi)),tau*L1,dg*tau*tau*V**2)


def value(a,b,c,t):
    y = mp.exp(-t)
    return 1+(a+b*t)*y+c*y*y


def finite_checks():
    A = mp.mpf("40")
    g = mp.mpf(".56")/A
    count = 0
    for q in (14,15):
        for L0,L1,V in ((-A**4,3*A**3,3*A**3),(A**3,-A**2,-A**2),
                         (A,0,0)):
            for t in (0,mp.mpf(".25"),mp.mpf("3.4")):
                for j in (0,1,2,4):
                    block = mp.matrix(q-j+1)
                    diag = 1
                    for i in range(j,q+1):
                        for l in range(j,q+1):
                            block[i-j,l-j] = (mp.exp(-t)*g**(i+l)
                                *(L0+L1*t+V*(i+l)))
                        block[i-j,i-j] += (-1)**(q-i)
                        diag *= (-1)**(q-i)
                    direct = diag*mp.det(block)
                    R = value(*coefficients(q,j,g,L0,L1,V),t)
                    # Infinite geometric sums vs. exact finite truncation.
                    assert abs(R-direct) < mp.mpf("1e-39")
                    count += 1
    print("Finite diagonal plus rank-two matrices compared to scalar model:",count)


def scalar_minimum(a,b,c):
    """Numerical illustration, not an interval enclosure."""
    a,b,c = mp.mpf(a),mp.mpf(b),mp.mpf(c)
    assert c >= 0
    h = lambda t: b-a-b*t-2*c*mp.exp(-t)
    points = [mp.mpf(0)]
    if c == 0:
        if b and (b-a)/b > 0:
            points.append((b-a)/b)
    elif a == b == 0:
        pass
    else:
        splits = [mp.mpf(0)]
        if 0 < b < 2*c:
            splits.append(mp.log(2*c/b))
        # Beyond 'end', h has the sign of its limiting affine function.
        if b:
            end = 1+(abs(b-a)+2*c)/abs(b)
        else:
            end = 1+max(0,mp.log(2*c/abs(a)))
        splits.append(max(end,splits[-1]+1))
        for lo,hi in zip(splits,splits[1:]):
            if h(lo) == 0:
                points.append(lo)
            if h(lo)*h(hi) < 0:
                for _ in range(250):
                    mid = (lo+hi)/2
                    if h(lo)*h(mid) <= 0:
                        hi = mid
                    else:
                        lo = mid
                points.append((lo+hi)/2)
    return min([mp.mpf(1)]+[value(a,b,c,t) for t in points])


if __name__=="__main__":
    mp.mp.dps = 85
    exact()
    finite_checks()
    assert scalar_minimum(0,0,0) == 1
    assert scalar_minimum(-3,0,1) == -1
    assert abs(scalar_minimum(-2,0,4)-mp.mpf(".75")) < mp.mpf("1e-65")
    assert abs(scalar_minimum(0,-1,0)-(1-mp.exp(-1))) < mp.mpf("1e-65")
    # Two positive stationary points, at 1 and 3, the first is minimal.
    c = 1/(mp.exp(-1)-mp.exp(-3))
    a = -2*c*mp.exp(-1)
    assert abs(scalar_minimum(a,1,c)-value(a,1,c,1)) < mp.mpf("1e-65")
    print("Five elementary extrema checks passed, including two stationary points")

