"""Interval check for the Taylor coefficients of S_q in stage 67, sections 15-17.
Requires python-flint 0.9.0. All assertions and reported bounds use Arb.
"""
from math import factorial
from flint import arb, arb_poly, arb_series, arb_mat, ctx

ctx.prec = 1280
ctx.cap = 384
degree_count = ctx.cap
Lmax, dmax = 64, 8


def short_phi(center):
    u = arb_series([center, 1])
    v = (4*u).exp()*arb.pi()
    y = arb_series([0])
    for m in range(1, 25):
        x = v*(m*m)
        y += x*(2*x-3)*(-x).exp()
    return u.exp()*y


def moments():
    # Bound Phi truncated at m=24 on complex disks of radius 1/4 by 100000.
    # Integrate its degree-383 Taylor polynomial times u^(2l-1) exactly in Arb.
    # See README for the real-axis and Taylor tails.
    a = [arb(0) for i in range(Lmax+1)]
    radius = arb(1)/32
    weights = [4*radius**(k+1)/(k+1) for k in range(0,degree_count+127,2)]
    for j in range(32):
        u = (2*j+1)*radius
        linear = arb_poly([u, 1])
        square = linear*linear
        ser = short_phi(u)
        f = arb_poly([ser[k] for k in range(degree_count)])*linear
        for l in range(1, Lmax+1):
            a[l] += sum(f[k]*weights[k//2] for k in range(0,len(f),2))
            f *= square
    bound = (4*2**127*(arb(100000)/(8**degree_count)*(arb(8)/7)
                       + arb(-950).exp())+arb(-3000).exp())
    assert bound < arb("1e-295")
    for l in range(1, Lmax+1):
        a[l] = (a[l]+arb(0,"1e-295"))/factorial(l-1)
        assert a[l] > 0
    return a


def fitted(a,q):
    # Equations for the coefficients of the monic Q_q in ascending order.
    mat = arb_mat([[a[2*q-i-j] for j in range(q)] for i in range(q)])
    b = arb_mat([[-a[q-i]] for i in range(q)])
    coeff = mat.solve(b)
    seq = [a[2*q-k] for k in range(2*q)]
    # Extend the moment sequence by the recurrence modulo Q_q.
    result = []
    for d in range(dmax+1):
        value = -sum(coeff[j,0]*seq[q+d+j] for j in range(q))
        seq.append(value)
        result.append((-1)**d*value/factorial(d))
    return result


def main():
    a = moments()
    base = short_phi(arb(0))
    assert 2*arb(-625).exp()*16**(2*dmax) < arb("1e-240")
    target = [base[2*d]+arb(0,"1e-240") for d in range(dmax+1)]
    print("q   abs_error_d0     abs_error_d1     max_abs_error_d0_to_8")
    for q in (4,8,12,16,20,24,28,32):
        predicted = fitted(a,q)
        error = [abs(v-u) for u,v in zip(target,predicted)]
        assert all(t.is_finite() and t > 0 for t in error)
        maximum = error[0]
        for t in error[1:]:
            maximum = maximum.max(t)
        assert (-1)**q*(target[0]-predicted[0]) > 0
        print(q, error[0].str(8), error[1].str(8), maximum.str(8),flush=True)
    print("Finite checks only. The asymptotic threshold is not tested.")


if __name__ == "__main__":
    main()
