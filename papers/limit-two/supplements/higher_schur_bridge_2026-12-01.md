# A scalar Darboux bridge past the critical block

Status: exact algebraic and Chebyshev-system reductions. This note does not prove a lower slope 2. It shows a way to avoid guessing the sign of a diagonal entry of a higher Schur block, and identifies the additional oscillation estimate needed.

## 1. Conventions and the genuinely controlled block

Let f=Psi_(2q), and put h_k=I^(k+1)Phi for k>=0 and h_(-j)=(-D)^(j-1)Phi for j>=1. Reversing the first q indices and conjugating signs in the derivative Hankel matrix gives

    A_q=[h_(i+j+1)]_(0<=i,j<q),
    v=(h_0,...,h_(q-1))^T,
    b_a=(h_(-a),h_(1-a),...,h_(q-1-a))^T.

At order q+s the remaining Schur block is s-dimensional. Correct leading determinant signs do not prescribe a sign for every diagonal entry of that block. This is why a high unfavorable diagonal derivative alone does not close the old argument.

## 2. An exact scalar family whose zero count IS constrained

Write W_q=W(f,f',...,f^(q-1)). Assume W_q never vanishes on an interval and define the monic differential operator

    L_q[y]=W(f,f',...,f^(q-1),y)/W_q.

The coefficients vary with t. The operator annihilates f,...,f^(q-1). For a>=0 put

    g_a(t)=L_q[f^(q+a)](t).

For every k for which the functions are defined,

    W(g_0,...,g_(k-1))=W_(q+k)(f)/W_q(f).                (1)

Proof: start with the derivative matrix of the q+k functions
f,...,f^(q+k-1). Replace rows q+i by evaluation of D^i L_q, for
i=0,...,k-1. These row operations have a unit lower triangular coefficient
matrix because D^i L_q is monic of order q+i. Their first q entries vanish.
The determinant therefore factors into W_q and W(g_0,...,g_(k-1)).

Consequently, if f(x+y) is weakly RR_(q+s+1), the previously proved
strict-lower-Wronskian theorem makes every W_(q+k), 1<=k<=s, nonzero.
The functions g_0,...,g_(s-1) form an extended complete Chebyshev system.
Every nonzero linear combination has at most s-1 zeros counting
multiplicity on the interval.

The extra rank q+s+1 is intentional: it avoids treating a possibly zero
top Wronskian under weak RR. This +1 does not affect a limiting slope.

Schur expansion gives a useful explicit formula. In the original
derivative basis,

    g_a=f^(2q+a)-v_der^T H_q(f)^(-1) b_der,a.

After the above reversal and sign congruence, define

    R_a(t)=h_(-a-1)(t)-v(t)^T A_q(t)^(-1)b_a(t).

Then g_a=(-1)^a R_a. Since h_(-a-1)=(-1)^a Phi^(a), the equivalent
derivative-sign convention is

    g_a=Phi^(a)-(-1)^a sum_(j=0)^(q-1) c_j h_(j-a),
    c=A_q^(-1)v.                                      (2)

One can instead define signed borders so that the correction is written
without explicit alternating factors; the zero-count conclusion is
unchanged. Do not mix the signed I-power and ordinary derivative
conventions.

For j<a, h_(j-a)=(-1)^(a-j-1)Phi^(a-j-1), so the high-derivative
part of (2) is Phi^(a)+sum_(j<a)(-1)^j c_j Phi^(a-j-1).
Accordingly its differential symbol is Q_q(-1/zeta), with Q_q defined
in Section 3, rather than Q_q(1/zeta).

Therefore the following is a valid sufficient failure criterion:

> If g_(s-1) has s distinct sign-changing zeros on a positive interval,
> then Psi_(2q) cannot be RR_(q+s+1).

For s=o(q), proving this criterion uniformly would yield the lower slope 2
along the resulting sequence. This avoids inversion of the entire
supercritical (q+s-1)-dimensional block.

What is missing is a uniform oscillation analysis of g_(s-1), not merely
Phi^(s-1). The coefficient-dependent correction can change its phase.

## 3. Exact Geronimus correction for the needed polynomial

The polynomial needed in (2) is NOT the normalized first column of A_q.
This distinction matters.

Let L_h[x^k]=h_k and L_nu[x^k]=h_(k+1), so L_nu=x L_h.
Let

    C_q(x)=sum_i (A_q^(-1))_(i0) x^i,
    D_q(x)=C_(q+1)(x)-C_q(x).

The reproducing-kernel identities give

    L_nu[x^i C_q(x)]=delta_(i0), 0<=i<q.

D_q is a multiple of the monic degree-q orthogonal polynomial for L_nu.
Assume D_q(0)!=0 and set

    beta_q=L_h[D_q]/D_q(0).

Then the desired denominator polynomial is exactly

    Q_q(x)=1-sum_(j=0)^(q-1)c_j x^(j+1)
          =D_q(x)/D_q(0)-beta_q x C_q(x).              (3)

Indeed Q_q(0)=1 and L_h[x^i Q_q]=0 for 0<=i<q. These are precisely
A_q c=v. Orthogonality of D_q handles i>=1, and the definition of beta_q
handles i=0.

The scalar has a determinant and Wronskian expression:

    beta_q
      = det[h_(i+j)]_(0<=i,j<=q)
          / det[h_(i+j+2)]_(0<=i,j<q)
      = (-1)^q P_(q+1,2q+1)/P_(q,2q+1).              (4)

To check the first equality, integrate the determinantal expression for
the monic orthogonal polynomial of L_nu against L_h and move the resulting
row (h_0,...,h_q) to the top. Its constant coefficient is
(-1)^q det[h_(i+j+2)]/det[h_(i+j+1)], which gives (4).

Thus first-column estimates need only one additional scalar
|beta_q| |(A_q^(-1))_00|. They do not automatically bound the desired
polynomial without that scalar.

## 4. A safe way to bound the Geronimus scalar under hypothetical RR

Assume RR_(q+2) at level 2q, hence also at all greater integration levels.
The mixed discrete Toda identity gives log-concavity in m:

    P_(p,m)^2-P_(p,m-1)P_(p,m+1)
      =P_(p+1,m+1)P_(p-1,m-1)>=0.

Apply this with p=q+1 and m=2q+2. All required levels are >=2q and all
orders <=q+2. Therefore

    P_(q+1,2q+1)
      <=P_(q+1,2q+2)^2/P_(q+1,2q+3).                (5)

The right side uses only the critical line and the region above it.
Combining (4) and (5) with

    b_q=|(A_q^(-1))_00|=P_(q-1,2q)/P_(q,2q)

gives an upper bound for |beta_q|b_q involving only such controlled
determinants:

    |beta_q|b_q <=
      P_(q+1,2q+2)^2 P_(q-1,2q)
      / [P_(q+1,2q+3)P_(q,2q+1)P_(q,2q)].          (6)

It would be invalid to use nonnegativity of P_(q,2q-1) here: regularity
at level 2q does not imply regularity one integration level lower.

If the earlier one-step extrapolation estimate in research_source_0.txt,
equation (10), is accepted, it yields, on a fixed compact positive t
interval,

    P_(q+1,2q+1) <=(2+o(1)) P_(q+1,2q+1)^(first).

Together with critical determinant comparisons, this bounds
|beta_full|b_full by a constant times |beta_first|b_first.

There is a useful first-mode simplification, CONDITIONAL on positivity
of its Cramer coefficient c_0:

    c_0=|d_1|-|beta_q|b_q,
    d_1=[x]D_q(x)/D_q(0).

Here d_1<0 and beta_q C_q(0)<0 by the alternating critical signs. Thus
c_0>=0 implies |beta_q|b_q<=|d_1|. Inserting this in (3) converts
normalized first-column coefficient bounds to bounds on the actual
Q_q coefficients. The root/first-mode agent is checking the required
first-mode Cramer positivity and quantitative column estimates.

## 5. Coefficient envelopes give only a limited root-count statement

Suppose the actual polynomial F_t(w)=1-sum_j c_j(t)w^(j+1) obeys

    |c_j(t)|<=E K^(j+1)/(j+1)!, E>=1.

Then |F_t(w)|<=E exp(K|w|). Jensen's formula, using F_t(0)=1, implies
that the number of roots in |w|<=1/a is at most

    [log E+2K/a]/log 2.                              (7)

This is useful if log E+K/a=o(a). It is NOT by itself an oscillation
transfer theorem, because the coefficients vary with t.

Here is an explicit caution, even with alternating coefficient signs.
For any theta(t), define

    F_t(w)=1-a(1-sin theta(t))w
             +a^2(1-cos theta(t))w^2-a^3 w^3.

All three nonconstant coefficient magnitudes fit the factorial envelope
with E=1 and K=3a. But

    F_t(i/a)=exp(i theta(t)).

Choosing theta(t)=-M t cancels an arbitrary phase exp(i M t), although
there are only three roots at every t. Thus a small per-t root count and
the coefficient envelope alone cannot establish preservation of the
theta derivative's alternating signs.

Additional t-regularity, appropriate root geometry, or a more direct
signed integral analysis is necessary. For example, Hurwitz stability
would exclude this arbitrary winding mechanism. The derivative-Jacobi
matrix has Hermitian part diag(beta_0,...,beta_(q-1)); hence negativity
of every beta_n would imply its eigenvalues lie in the left half-plane.
Such a uniform sign/phase argument has not been proved here.

## 6. Status

The exact ECT/Darboux criterion, Geronimus identity, and safe discrete
Toda upper reduction are useful bridges. They make the outstanding task
precise: prove enough oscillation of the canonically transformed scalar
g_(s-1), or control its correction in a way that cannot cancel those
oscillations. No claim of a completed lower-2 proof is made.
