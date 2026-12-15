"""Finite Arb checks for stage 68. Requires ../deficit-67/kernel67.py."""
import sys
from pathlib import Path
from math import factorial
from flint import arb, arb_series, arb_mat, ctx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"deficit-67"))
import kernel67


if not __debug__:
    raise SystemExit("Run without -O")


def coefficient_check():
    with ctx.workprec(2304):
        ctx.cap = 513
        u = arb_series([0,1])
        v = (4*u).exp()*arb.pi()
        phi = arb_series([0])
        for j in range(1,41):
            x = v*(j*j)
            phi += x*(2*x-3)*(-x).exp()
        phi *= u.exp()
        b = arb.pi()/8
        tail = 2*(arb(-1681)/2).exp()*(4*b)**512
        assert tail < arb("1e-250")
        c = [(-1)**d * phi[2*d]*b**(2*d)+arb(0,"1e-250")
             for d in range(257)]
        print("Dyadic blocks of S(-rho z). k, argmax and max |c_d|, sum |c_d|^2/k^4")
        for k in (4,8,16,32,64,128):
            j = max(range(k,2*k),key=lambda d: abs(c[d]).mid())
            assert all(abs(c[j]) > abs(c[d]) for d in range(k,2*k) if d!=j)
            norm = sum(x*x for x in c[k:2*k])/k**4
            assert norm > 0 and abs(c[j]) > 1
            print(k,j,abs(c[j]).str(8),norm.str(8),flush=True)
    ctx.cap = kernel67.degree_count


def sign_and_filter():
    a = kernel67.moments()
    s = kernel67.short_phi(arb(0))
    assert 2*arb(-625).exp()*16**16 < arb("1e-240")
    a0 = [s[2*d]+arb(0,"1e-240") for d in range(9)]
    def val(l):
        return a[l] if l>0 else (-1)**(-l)*factorial(-l)*a0[-l]
    print("n, positive F_j on L=2n-8..2n and j=1..n+1, total, |g(0)|, |g^(4)(0)|")
    for n in (8,12,16,20,24,28,32):
        m = 2*n
        cnt = 0
        for L in range(m-8,m+1):
            for j in range(1,n+2):
                mat = arb_mat([[val(L-u-v) for v in range(j)] for u in range(j)])
                f = mat.det()*(-1)**(j*(j-1)//2)
                assert f>0 or f<0, (n,L,j,f)
                cnt += int(f>0)
        # Work in the unscaled variable. Q is the monic polynomial for w=1.
        mat = arb_mat([[val(m-i-j) for j in range(n)] for i in range(n)])
        low = mat.solve(arb_mat([[-val(n-i)] for i in range(n)]))
        q = [low[i,0] for i in range(n)]+[arb(1)]
        p = [sum(q[n-i]*q[n-k+i] for i in range(max(0,k-n),min(k,n)+1))
             for k in range(m+1)]
        pred = kernel67.fitted(a,n)
        g = []
        for d in range(9):
            via_moments = sum(p[l]*val(l-d) for l in range(m+1))
            via_error = sum(p[l]*(-1)**(d-l)*factorial(d-l)*(a0[d-l]-pred[d-l])
                            for l in range(d+1))
            assert via_moments.overlaps(via_error)
            assert via_moments.is_finite() and via_error.is_finite()
            g.append(abs(via_moments))
        assert g[0]>0 and g[4]>0
        assert cnt == 9*(n+1)
        print(n,cnt,9*(n+1),g[0].str(8),g[4].str(8),flush=True)


if __name__=="__main__":
    coefficient_check()
    sign_and_filter()
    print("Finite checks passed. No asymptotic threshold tested.")
