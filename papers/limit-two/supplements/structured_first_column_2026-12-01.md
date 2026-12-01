# Structured inverse control from first columns

Status: exact new algebraic reduction and a route to first-column comparison for the critical block. This does not prove the limit 2, does not bound the full supercritical Schur scalar, and does not use RH. The theta comparison below explicitly uses the already supplied canonical-weight comparison of the R-family, whose underlying estimate is in research_source_0.txt; that substantial input is not re-proved here.

## 1. Exact Christoffel–Darboux identity requiring only two first columns

Let mu_k be any real moment sequence for which the Hankel matrices A_q=[mu_(i+j)] and A_(q+1) are invertible, and let

    C_q(x)=sum_(i=0)^(q-1) (A_q^(-1))_(i0) x^i,
    D_q(x)=C_(q+1)(x)-C_q(x).

If D_q(0) is nonzero, then the whole inverse has generating polynomial

    K_q(x,y)=sum_(i,j=0)^(q-1) (A_q^(-1))_(ij) x^i y^j
            =[x C_q(x)D_q(y)-y D_q(x)C_q(y)]/[D_q(0)(x-y)].       (CD)

The apparent singularity at x=y is removable. Only the first columns at orders q and q+1 occur.

Proof. For the quasi-definite functional L(x^k)=mu_k, let p_n be monic orthogonal polynomials and h_n=L(p_n^2). The reproducing kernel is K_q=sum_(n<q) p_n(x)p_n(y)/h_n, and C_q(x)=K_q(x,0). Consequently

    D_q(x)=p_q(x)p_q(0)/h_q.

The usual polynomial Christoffel–Darboux identity is

    (x-y)K_q(x,y)
      =[p_q(x)p_(q-1)(y)-p_(q-1)(x)p_q(y)]/h_(q-1).

Set y=0 to solve for p_(q-1)(x), substitute this expression back into the identity, and use p_q(x)/p_q(0)=D_q(x)/D_q(0). This gives (CD). As a polynomial identity, it extends whenever the stated inverses and D_q(0) exist, even if intermediate Hankel determinants vanish, by algebraic continuation.

Exact rational checks passed for q=1,...,6 for both mu_k=U^(k+1)/(k+1)! and mu_k=[U^(k+1)+V^(k+1)/7]/(k+1)!, U=7/3,V=5/2.

## 2. A stable coefficient estimate

Write c_(q,i)=(A_q^(-1))_(i0), b_q=|c_(q,0)|. Assume that c_(q,0) and c_(q+1,0) have opposite signs. Then

    |D_q(0)|=b_q+b_(q+1),

so the denominator in (CD) is a sum in modulus, not a difference of nearly equal positive quantities.

Suppose for one K>0 that

    |c_(q,i)| <= b_q K^i/i!,
    |c_(q+1,i)| <= b_(q+1) K^i/i!.

Then |[x^i]D_q| <= |D_q(0)| K^i/i!. Comparing coefficients in (CD) gives

    (A_q^(-1))_(ij)
      = 1/D_q(0) sum_(ell=0)^j
        [c_(q,i+ell) d_(j-ell)-d_(i+ell+1)c_(q,j-ell-1)],

with out-of-range coefficients zero and d_i=[x^i]D_q. Therefore

    |(A_q^(-1))_(ij)|
      <= 2 b_q (2K)^(i+j)/(i+j)!
      <= 2 b_q (2K)^(i+j)/(i!j!).                         (B)

This controls every inverse entry through the amplitude b_q and normalized FIRST COLUMN coefficients. The amplitude b_(q+1) cancels. No lower bound for a smallest singular value enters.

For the critical theta block, mu_k=b_(k+1)(t), b_j=I^(j+1)Phi(t). The determinant sign is epsilon_q. The principal cofactor at (0,0) has sign epsilon_(q-1), so c_(q,0) has sign (-1)^(q-1), provided the known critical positive determinants are used. Thus the opposite-sign assumption follows at the critical levels.

## 3. Why first-column cofactors avoid the signed row transformation

The critical matrix is A_q=[b_(i+j+1)]_(0<=i,j<q). To compute c_(q,j), delete row 0 and column j. The remaining rows 1,...,q-1 are CONSECUTIVE. Reverse them. Their entries have representations using consecutive derivatives g^(0),...,g^(q-2), where

    g(t)=exp(t) X exp(-X), X=pi exp(4t),

and a column subset of the critical family

    R_q(u), R_(q+1)(u), ..., R_(2q-1)(u),
    R_k(u)=sum_(a_n<u) n^(-1/2)
             [(u-a_n)^(k-1)/(k-1)!-(u-a_n)^k/k!],
    a_n=(log n)/2.

Because the derivative rows are consecutive, their determinant is EXACTLY a positive factor times the exponential Vandermonde Delta(exp(4u)). There is no backtransform from monomial rows involving signed coefficients. The column minor of the R-family is precisely the object covered by its positive canonical-weight comparison on 0<u<B.

The cofactor sign, when central positivity and the tail estimate below hold, is epsilon_(q-1). Including the algebraic cofactor sign gives

    sign c_(q,j)=(-1)^(q-1+j).

Thus under this sign pattern all shared coefficients of C_(q+1)-C_q also add in modulus. The bound in Section 2 only needs the sign at j=0, however.

## 4. Uniform tail control for the gapped column cofactors

Here is the extension of the tail step needed in Section 3. Let p=q or q-1, and use a column subset of R_q,...,R_(2q-1) of size p. Freeze p-1 integration nodes v_1,...,v_(p-1). By linearity in the remaining row, the full R-determinant as a function of its node u is

    sum_(a_n<u) n^(-1/2) P(u-a_n),

where P is one polynomial of degree at most 2q-1 (its coefficients depend on the frozen nodes). On a fixed interval J=[a,b] strictly inside (0,a_2), this is exactly P(u). If P is identically zero the assertion below is immediate. Otherwise factor P(u)=c prod_(k=1)^d(u-z_k), with possibly complex roots.

Set

    M=|c| prod_k(1+|z_k|) prod_j(1+exp(4v_j)).

Uniformly in every complex root z and real v>=0, the averages on J of

    log(|u-z|/(1+|z|)),
    log(|exp(4u)-exp(4v)|/(1+exp(4v)))

are bounded below by constants depending only on J. This follows by rescaling logarithmic distance on a fixed interval, with the far-root and far-v cases bounded directly. Jensen therefore gives

    integral_J |P(u)| prod_j|exp(4u)-exp(4v_j)|
                exp(5u-X exp(4u)) du
       >= M exp(-Cq-X exp(4b)).

On the other hand, for u>=0 and 0<=u-a_n<=u,

    |P(u-a_n)| <= |c| prod_k(1+|z_k|)(1+u)^(2q-1),
    sum_(a_n<u) n^(-1/2) <= 2 exp(u),
    prod_j |exp(4u)-exp(4v_j)|
        <= exp(4(p-1)u) prod_j(1+exp(4v_j)).

Thus the tail u>B divided by the reference integral over J is at most

    exp(Cq+X exp(4b))
      integral_B^infinity (1+u)^(2q-1)
                    exp((4p+2)u-X exp(4u)) du.

Use log(1+u)<=u, retain half of the negative exponential at u=B, and bound the remaining full integral by a gamma integral. The resulting bound is

    exp(Cq log q-X[exp(4B)/2-exp(4b)]).

For B=(1/4)log(C_0 q log q), with a sufficiently large fixed C_0, this is eta_q<=exp(-c q log q), uniformly in frozen nodes, gapped column index and X>=pi. Enlarging C_0 changes B by only a constant, so the existing R-family central estimates retain their asymptotic bounds.

Integrating the frozen nodes and taking the union over the p possible outside coordinates gives outside absolute mass <=p eta_q times the total absolute mass. Central positivity then implies outside absolute mass <=[p eta_q/(1-p eta_q)] times central mass. This argument applies separately to the full theta family and the first-mode family.

Consequently, IF the prior canonical-weight comparison gives exp(-D_q)<=central_full/central_first<=exp(D_q), uniformly for all column subsets, then both full integrals satisfy the same comparison up to exp(-c q log q) errors. At critical order the stated prior estimate gives D_q=O(1). Applying it to both a cofactor and the determinant yields

    exp(-C)<= c_(q,j)(theta)/c_(q,j)(first-mode) <=exp(C),

uniformly in j=0,...,q-1, t>=0 and sufficiently large q. The quotient is positive. This is a comparison for the inverse FIRST COLUMN itself; it avoids the unresolved arbitrary signed row backtransform in earlier notes.

This last statement depends on the prior canonical-weight comparison, rather than being an independent proof of that comparison.

## 5. What remains even after the column comparison

We still need quantitative estimates for the first-mode column. A plausible useful target, for fixed t and U comparable to log q, is

    b_q <= exp(C q/log q),
    |c_(q,j)|/b_q <= C_* (C q^2/U)^j/j!.

The atom formula has b_q=q/U and exactly the q^(2j)/j! normalized column scale. It does NOT give the correct amplitude b_q for the smooth first-mode weight.

Exploratory mpmath computations for first-mode Phi, t=0 (not interval certificates) give:

 q    log|c_(q,0)|      (log|c_(q,0)|) log(q)/q
 4      9.4051                    3.26
 8     13.6115                    3.54
16     20.6382                    3.58
32     32.5550                    3.53
64     53.0267                    3.45

This supports, but does not prove, an exp(O(q/log q)) amplitude. It also shows why the atom's polynomial amplitude cannot simply be assumed. The normalized first coefficient |c_(q,1)/c_(q,0)| U/q^2 with U=(log q)/4 was respectively about 1.60,1.99,2.10,2.08,2.02.

Finally, Aq is the critical block at m=2q. At rank r=q+s the remaining Schur complement has dimension s. Global RR imposes its leading-minor signs, not an arbitrary prescribed sign on each diagonal entry. Bounds on Aq inverse alone do not control the full supercritical inverse H_(r-1)(Psi_m)^(-1), and do not immediately determine the sign of that s by s Schur complement. This higher-block issue remains in addition to the one-mode column estimates. No conclusion m(r)/r ->2 follows from the present note.
