# First-mode inverse-column shapes and Padé border coefficients

## Status and scope

This is a self-contained first-mode estimate. It proves normalized inverse-column bounds, and bounds a different vector of Padé border coefficients without an unknown inverse amplitude. It also proves the sign of those border coefficients. It does not prove the conjectural bound on the inverse-column amplitude, does not independently prove a full-theta comparison, and does not prove the limit 2.

All constants below can depend on a fixed compact interval of t and on fixed positive bounds for L/n. Statements are for sufficiently large n. No numerical experiment is an input.

Set

    X = pi exp(4t),
    g(t) = exp(t) X exp(-X),
    Phi1(t) = exp(t) X(2X-3) exp(-X),
    I f(t) = integral_t^infinity f(v) dv.

Then Phi1=-(D+1)g/2, and for k>=2,

    I^k Phi1(t) = (1/2) integral_0^infinity g(t+u) R_(k-1)(u) du,
    R_j(u) = u^(j-1)/Gamma(j) - u^j/Gamma(j+1).

At the critical level let

    A_q = [I^(i+j+2) Phi1(t)]_(0<=i,j<q),
    c_(q,j) = (A_q^(-1))_(j0),
    b_q = |c_(q,0)|,
    v_i = I^(i+1) Phi1(t),
    d = A_q^(-1) v.

The letters c and d denote different vectors.

### Theorem

Uniformly for t in a fixed compact subinterval of [0,infinity), there is C such that

    |c_(q,j)|/b_q
      <= q^C (C q^2/log q)^j/j!,                     0<=j<q,      (T1)

and

    |d_j|
      <= q^C (C q^2/log q)^(j+1)/(j+1)!,            0<=j<q.      (T2)

The signs are

    sign c_(q,j) = (-1)^(q-1+j),
    sign d_j = (-1)^j.                                             (T3)

In particular d_0>0. The proof of (T2) does not use a bound for b_q.

More generally, (T1) holds for the first inverse column of

    A_(n,m) = [I^(m-2n+2+i+j) Phi1(t)]_(0<=i,j<n)

whenever L=m-n satisfies delta n<=L<=C_0 n. Negative powers of I in this display mean the corresponding powers of -D. The inverse column sign is still (-1)^(n-1+j). The same proof bounds the analogous border vector, using R_(L-1) instead of R_L, provided L-1 remains comparable to n.

## 1. Exact initial Wronskians

Fix an integer L>=1. For a family of n functions set

    f_j(u)=R_(L+j)(u),
    g_j(u)=u^(L+j-1)/Gamma(L+j),       0<=j<n.

Write W_k(f)=W(f_0,...,f_(k-1)), W_0=1. The following identity is exact:

    W_k(f)(u)/W_k(g)(u) = Q_k(u),
    Q_k(u) = sum_(s=0)^k binom(k,s)(-u)^s Gamma(L+k-s)/Gamma(L+k)
           = E[(1-u/Y)^k],       Y~Gamma(L+k,1).                    (1)

Here k is an integer. To prove (1), expand the Wronskian multilinearly in

    f_j = g_j - u^(L+j)/Gamma(L+j+1).

If one shifted column is followed by an unshifted column, their monomial degrees coincide and that term vanishes. Thus only suffixes of shifted columns survive. A suffix of length s changes the degree Vandermonde by the factor binom(k,s), and changes the normalization by Gamma(L+k-s)/Gamma(L+k). This gives (1).

## 2. A Poisson-dominated representation of the positive part

Let 0<=u<=B, where B<=C_B log n, and assume delta n<=L<=C_0 n. For real k>=0 define

    Q_k^+(u) = [1/Gamma(L+k)]
               integral_u^infinity e^(-y)y^(L-1)(y-u)^k dy.

Substituting y=u+z and expanding (z+u)^(L-1) gives

    Q_k^+(u) = e^(-u) sum_(ell=0)^(L-1) a_ell(k),
    a_ell(k) = binom(L-1,ell) u^ell Gamma(L+k-ell)/Gamma(L+k).       (2)

For ell<L-1,

    a_(ell+1)/a_ell
       = [u/(ell+1)] [(L-1-ell)/(L+k-1-ell)]
       <= u/(ell+1).                                               (3)

The distribution with weights a_ell, after normalization, is stochastically dominated by Poisson(u). One direct justification is that its likelihood ratio relative to Poisson(u), extended by zero for ell>=L, is nonincreasing in ell. Therefore

    E ell <= u,
    E ell^2 <= u^2+u,
    Pr(ell>L/2) <= exp(-c L log L),                                 (4)

uniformly for the stated u, L and 0<=k<=n. The last bound is the elementary Poisson Chernoff bound, since u=O(log n) and L is comparable to n.

A sharper variance bound is useful. Define the birth rates

    lambda_ell=(ell+1)a_(ell+1)/a_ell
              =u(L-1-ell)/(L+k-1-ell),          0<=ell<L-1,
    lambda_(L-1)=0.

They are nonincreasing in ell, including at the last endpoint. Summation using a_(ell+1)(ell+1)=a_ell lambda_ell gives

    E ell=E lambda_ell,
    E[ell(ell-1)]=E[ell lambda_ell].

Therefore

    Var(ell)=E ell+Cov(ell,lambda_ell)<=E ell<=u.                  (4a)

The covariance is nonpositive because its two arguments are respectively increasing and decreasing functions of ell.

Put F(k)=log Q_k^+(u). The logarithmic derivatives of the summands in (2) are

    delta_ell = d/dk log a_ell
              = -sum_(a=1)^ell 1/(L+k-a),
    delta_ell' = sum_(a=1)^ell 1/(L+k-a)^2.

Consequently

    F''(k) = E delta_ell' + Var(delta_ell) >= 0.                    (5)

For ell<=L/2, the absolute values satisfy

    |delta_ell|<=2ell/L,
    delta_ell'<=4ell/L^2.

For the remaining ell, one can use |delta_ell|<=1+log L and delta_ell'<=pi^2/6. To estimate the variance, truncate delta_ell at ell=floor(L/2). The truncated function is 2/L-Lipschitz, so its variance is at most 4 Var(ell)/L^2<=4u/L^2. The difference from the untruncated function has squared mean bounded by (1+log L)^2 times the exponentially small tail probability in (4). Equations (4)-(5) consequently imply

    |F'(k)| <= C u/L + exp(-cL log L),
    0<=F''(k) <= C u/L^2 + exp(-cL log L).                       (6)

The exponential error may absorb any fixed power of L or log L.

For integer k, Q_k-Q_k^+ is the integral over 0<y<u with the signed factor (y-u)^k. Its absolute value is at most

    u^(L+k)/(L Gamma(L+k)) <= exp(-cL log L),                      (7)

uniformly for 0<=k<=n and 0<=u<=B. Also Q_k^+>=e^(-u), by its ell=0 term. Hence Q_k is strictly positive in this range, and replacing log Q_k^+ by log Q_k in any of the finite differences below costs only exp(-cL log L). At k=0 the same argument compares Q_0=1 to Q_0^+.

It follows from (6) that

    |log Q_1(u)| <= C u/L + exp(-cL log L),
    |log Q_k+log Q_(k-2)-2log Q_(k-1)|
       <= C u/L^2 + exp(-cL log L),            2<=k<=n.             (8)

## 3. Comparison of all node minors

For a family with positive initial Wronskians, use its canonical weights

    w_1=W_1,
    w_k=W_k W_(k-2)/W_(k-1)^2,                 2<=k<=n.

All these weights are positive on (0,B), by (1) and (7). The relative logarithmic errors between the f and g weights are the expressions in (8). Thus, with d_k a uniform bound for the kth weight error,

    d_1 <= C B/L+exp(-cL log L),
    d_k <= C B/L^2+exp(-cL log L),              k>=2.

The families have the same leading terms at zero. In the canonical integration representation this means that the lower integration endpoint is zero and all required lower initial conditions vanish. Explicitly, the jth basis function is

    w_1(u) integral_0^u w_2(v_2)
                   integral_0^(v_2) w_3(v_3) ...
                   integral_0^(v_j) w_(j+1)(v_(j+1)) dv_(j+1)...dv_2.

For j=0 the expression is just w_1. This follows by successively dividing by the first function and differentiating; the matching vanishing orders at zero fix all integration constants.

For clarity, positivity and weight counts hold for arbitrary column subsets, not only initial subsets. Given an ordered subset of columns, if its smallest index is zero, divide out w_1 and subtract adjacent rows; the remaining entries are integrals over consecutive node intervals. If its smallest index is positive, apply the continuous Cauchy-Binet formula to the integrations from zero; the determinant of their indicator kernels is 0 or 1 on ordered integration nodes. Repeat this operation. It represents the minor as a positive multiple integral with a domain determined only by the original nodes and column indices. At level k, the number of occurrences of w_k is the number of selected column indices at least k-1, and is at most n-k+1.

The representation is common to the f and g families. Therefore every nonzero node minor of the same column subset satisfies

    exp(-D)<=det[f_(j_b)(u_a)]/det[g_(j_b)(u_a)]<=exp(D),
    D<=sum_(k=1)^n (n-k+1)d_k <= C_delta B.                      (9)

Here 0<u_1<...<u_p<B and 0<=j_1<...<j_p<n. Both determinants are strictly positive. In particular all these comparisons cost only n^C.

## 4. Passing from central node minors to full integrals

The same polynomial tail argument works for every column subset used here. The details are recorded to make the use of (9) on unbounded domains explicit.

After freezing all but one integration node, a one-mode R node determinant is a polynomial P(u) of degree at most L+n-1=O(n). The monomial determinant has the same degree bound. The other determinant in Andréief is the determinant of consecutive derivatives of g. Since g^(i)(t+u)/g(t+u) is a polynomial in X e^(4u) of degree i and leading coefficient (-4)^i, this determinant is an explicit constant times

    prod_i exp(5u_i-Xe^(4u_i)) Delta(e^(4u)).

Choose a fixed interval J=[a,b] strictly inside (0,infinity). If P is not identically zero, factor it over the complex numbers and set

    M=|leading coefficient of P| prod_roots(1+|z|)
                                prod_frozen_nodes(1+e^(4v_j)).

Uniformly in every complex root z and real v>=0, the averages on J of

    log(|u-z|/(1+|z|)),
    log(|e^(4u)-e^(4v)|/(1+e^(4v)))

are bounded below. Jensen's inequality gives the lower bound

    integral_J |P(u)| prod_j|e^(4u)-e^(4v_j)|
                     exp(5u-Xe^(4u)) du
       >= M exp(-Cn-Xe^(4b)).                                    (10)

If P is zero, both the conditional reference integral and its tail are zero.

On u>=0, polynomial factorization gives

    |P(u)| <= |leading coefficient| prod_roots(1+|z|)(1+u)^(Cn),

and every frozen exponential difference is at most

    e^(4u)(1+e^(4v_j)).

Consequently the tail u>B divided by the reference (10) is bounded by

    exp(Cn+Xe^(4b))
    integral_B^infinity (1+u)^(Cn) exp(Cn u-Xe^(4u)) du
       <= exp(C'n log n-X[e^(4B)/2-e^(4b)]).                      (11)

For the last inequality, use log(1+u)<=u, retain half the negative exponential at the cutoff, and bound the rest by a gamma integral. Choose

    B=(1/4)log(C_1 n log n)

with a sufficiently large fixed C_1. Since X is bounded below by a positive constant, (11) is at most eta_n=exp(-cn log n), uniformly in the frozen nodes, column subset and fixed compact t interval.

After integrating frozen nodes, a union bound shows that the mass outside the central cube is at most p eta_n times the total absolute mass. Central positivity then implies that the outside absolute mass is at most p eta_n/(1-p eta_n) times central mass. Thus all full signed integrals have the central sign, and (9) extends to their ratios with only exponentially small additional errors.

## 5. A reciprocal-moment bound for the comparison ensemble

Let p<=C_2 n and delta n<=alpha<=C_3 n. Consider the positive probability density on (0,infinity)^p proportional to

    prod_(i=1)^p u_i^alpha exp(5u_i-Xe^(4u_i))
                 |Delta(u) Delta(e^(4u))|.                       (12)

Let

    U=(1/4)log(n/X),

so U is comparable to log n on a fixed compact t interval. For every coordinate and every frozen choice of all other nodes,

    E[1/u_i | all other nodes] <= C_delta/U.                       (13)

Here is an elementary proof. Freeze nodes v_1,...,v_(p-1), choose a small fixed delta_0<=1/3, and set

    F_v=prod_j(U+v_j) max(e^(4delta_0 U),e^(4v_j)).

The numerator of the conditional inverse moment restricted to 0<u<delta_0 U is at most

    F_v e^(5delta_0 U) (delta_0 U)^alpha/alpha.                    (14)

For a lower bound for the denominator, restrict u to J_U=[U/3,2U/3]. On this interval,

    u^alpha >= (U/3)^alpha,
    Xe^(4u) <= X^(1/3)n^(2/3) <= Cn^(2/3).

The mean of log(|u-v|/(U+v)) on J_U is bounded below uniformly in v>=0; this is the elementary integral of logarithmic distance after scaling by U. Also

    |e^(4u)-e^(4v)|
      >= max(e^(4delta_0 U),e^(4v)) (1-e^(-4|u-v|)).

The integral on the real line of -log(1-e^(-4|s|)) is finite. Thus the mean of the logarithm of the last factor on J_U is bounded below uniformly for U>=1. Jensen's inequality for the product of all these factors gives

    conditional denominator
      >= (U/3)^(alpha+1) F_v exp(-Cp-Cn^(2/3)).                   (15)

The ratio of (14) to (15) is bounded by

    [3/(alpha U)](3delta_0)^alpha
       exp(Cp+Cn^(2/3)+5delta_0 U).

Because alpha>=delta n and p<=C_2 n, choosing delta_0 sufficiently small makes this <=exp(-cn)/U. On u>=delta_0 U the inverse u is at most 1/(delta_0 U). This proves (13).

Repeated conditioning gives, for any set J of distinct coordinate indices,

    E prod_(i in J) (1/u_i) <= (C_delta/U)^|J|.

Consequently

    E e_j(1/u_1,...,1/u_p)
       <= binom(p,j)(C_delta/U)^j.                               (16)

No assertion that all particle differences are bounded is used here.

### Fixed higher inverse powers and a central cutoff

The same proof gives, for every fixed positive integer k,

    E[u_i^(-k) | all other nodes] <= C_k/U^k.                     (16a)

In (14), replace (delta_0 U)^alpha/alpha by

    (delta_0 U)^(alpha-k+1)/(alpha-k+1).

After division by (15), the small-u contribution is at most

    [3^k/((alpha-k+1)U^k)](3delta_0)^(alpha-k+1)
       exp(Cp+Cn^(2/3)+5delta_0 U),

which is exponentially small for each fixed k. The large-u contribution is at most (delta_0 U)^(-k). In particular (16a) holds with k=2, with a constant independent of p and alpha in the stated ranges.

These proofs are unchanged if every particle is restricted to (0,B), as long as B>=2U/3: the lower-reference interval used in (15) remains available, and the large-u estimate only becomes easier. Thus (13), (16) and (16a) also hold for the centrally truncated comparison ensemble.

### The first-mode Gamma factor does not spoil these conditional moments

Let m be large, p<=m-1, and B<=C_B log m. On (0,B)^p define

    G_(p,m)(u)=E prod_(i=1)^p (1-u_i/Y),     Y~Gamma(m,1).

For all frozen v_1,...,v_(p-1) in (0,B), its exact affine dependence on the remaining coordinate is

    G_(p,m)(u,v)=A(v)-u H(v),
    A(v)=E prod_j(1-v_j/Y),
    H(v)=E[Y^(-1)prod_j(1-v_j/Y)].

Uniformly in the frozen nodes,

    A(v)>0,   0<H(v)/A(v)<=C/m.                                  (16b)

To see this, on Y>=m/2 each factor is positive and at least 1-2B/m. Restricting further to Y<=2m gives a lower bound exp(-CB) for A and exp(-CB)/m for H. The Gamma probability of Y<m/2 is exponentially small in m. On B<=Y<m/2 the products are bounded by 1, and the extra Y^(-1) is harmless because B tends to infinity. On 0<Y<B, use

    |prod_j(1-v_j/Y)| <= (2B/Y)^(p-1).

The resulting absolute integrals for A and H are at most

    (2B)^(p-1) B^(m-p+1)/[(m-p+1)Gamma(m)],
    (2B)^(p-1) B^(m-p)/[(m-p)Gamma(m)],

respectively. Both are exp(-m log m+O(m log log m)), uniformly p<=m-1. Thus the small-Y contribution cannot change either sign. On Y>=m/2 the H integrand is at most 2/m times the A integrand; the other pieces are negligible relative to the lower bound for A. This proves (16b).

Consequently, for 0<=u<=B,

    1-CB/m <= G_(p,m)(u,v)/G_(p,m)(0,v) <= 1.                    (16c)

The conditional law obtained by multiplying the centrally truncated comparison density by G_(p,m) therefore changes any nonnegative conditional expectation by at most the factor (1-CB/m)^(-1). It follows that all the conditional inverse moment estimates above, particularly E[u_i^(-2)|others]<=C/U^2, remain valid after inclusion of the first-mode Gamma factor. This is uniform, for example, for m=2q, p<=q and alpha=m-p-1, since then alpha is comparable to q.

For (16b), one may always choose B tending to infinity as in the main cutoff. For a smaller bounded cutoff the same conclusion follows by enlarging B in the estimates, without changing the domain of the frozen nodes.

## 6. First inverse-column cofactors

It is convenient to derive the general n,m statement. Put L=m-n and a_k=I^k Phi1. Reverse the rows of

    A_(n,m)=[a_(m-2n+2+i+j)]

and multiply row i by (-1)^i. The two determinant signs cancel. The resulting jth column consists of consecutive derivatives of

    a_(L+1+j)=(1/2) integral_0^infinity g(t+u)R_(L+j)(u)du.

For the cofactor giving inverse entry (j,0), delete row 0 and column j before the reversal. The remaining derivative rows are consecutive of orders 0,...,n-2, and the R columns are R_L,...,R_(L+n-1), omitting j. Therefore Andréief, (9) and the tail bound apply directly.

Let p=n-1. In the monomial comparison, omitting column 0 gives the node determinant

    [prod_i u_i^L] Delta(u) / prod_(k=1)^(n-1) Gamma(L+k).

Omitting column j gives

    [prod_i u_i^(L-1)] Delta(u) e_(p-j)(u)
      / prod_(0<=k<n, k!=j) Gamma(L+k).

The ratio of their integrals is therefore exactly

    Gamma(L+j)/Gamma(L) * E e_j(1/u),                             (17)

where the expectation is for (12) with p=n-1 and alpha=L. Since both actual cofactors are within n^C of their monomial counterparts, their ratio is at most that same type of factor times (17). Finally

    Gamma(L+j)/Gamma(L) <= (L+j)^j <= (C n)^j,
    binom(n-1,j) <= n^j/j!,
    U >= c log n.

Combining these inequalities with (16) proves (T1).

The sign of a p by p derivative determinant of g on increasing nodes is (-1)^(p(p-1)/2); the R node minors have positive full integral by Sections 3-4. The cofactor contributes (-1)^j, and the determinant of the full n by n matrix has sign (-1)^(n(n-1)/2). Thus the inverse-column sign is exactly (-1)^(n-1+j).

## 7. Direct Padé border coefficients

Return to n=q, m=2q. When solving A_q d=v, the same row operations turn v into consecutive derivatives of

    I^q Phi1=(1/2) integral_0^infinity g(t+u) R_(q-1)(u)du.

Cramer's rule for d_j replaces R_(q+j) by R_(q-1) in the column family R_q,...,R_(2q-1). Reordering this new column to the front costs (-1)^j. Apply Sections 1-4 to the extended one-mode family

    R_(q-1),R_q,...,R_(2q-1),

whose size is q+1 and whose base index q-1 is still comparable to that size. All its relevant central minors and full integrals are positive. Thus sign d_j=(-1)^j, in particular d_0>0.

For the monomial family, label these extended columns by k=0,...,q. The denominator selects k=1,...,q, whereas the numerator selects every k except j+1. The exact ratio of sorted node determinants is

    Gamma(q+j)/Gamma(q-1) * e_(j+1)(1/u).                        (18)

The corresponding denominator ensemble has p=q and alpha=q-1 in (12). By (16),

    E e_(j+1)(1/u) <= binom(q,j+1)(C/log q)^(j+1).

Also Gamma(q+j)/Gamma(q-1) is a product of j+1 factors at most 2q. Equations (9), (18) and the tail bound prove (T2).

## 8. Uses and limitations

1. The exact first-column Christoffel-Darboux reconstruction in structured_first_column_2026-12-01.md can now use a proved normalized column estimate. The prefactor q^C may be retained explicitly; it is subexponential in q.

2. The amplitude b_q remains unbounded at the desired scale here. In particular, this note does not prove b_q<=exp(Cq/log q).

3. If an independently established critical full-theta/first-mode comparison is used for first inverse columns and their cofactors, (T1) transfers at the critical levels at its stated comparison cost. This is a separate input.

4. The direct proof of (T2) uses the extended family starting at R_(q-1). A full-theta canonical comparison for that extended family has not been established here. One must not transfer (T2) or its sign to full theta by fiat. A separate Geronimus identity plus an RR-dependent determinant comparison may provide another route; that argument is outside this note.

5. These bounds do not determine the sign of a higher-dimensional Schur complement and do not prove a value for the asymptotic threshold.

## Algebraic checks

Exact symbolic checks (not used as proof) verified (1) for L=2,3,5 and 1<=k<=4, and the factorial and elementary-symmetric factor in (18), including its Cramer sign, for q=2,...,6 on rational node sets.
