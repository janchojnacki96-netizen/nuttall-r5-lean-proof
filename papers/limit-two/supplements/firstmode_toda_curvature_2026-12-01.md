# First-mode Toda curvature from a translated positive ensemble

Status: a route that proves the natural upper bound for the first-mode Toda curvatures, using the fixed-inverse-power lemma in `firstmode_column_shape_2026-12-01.md`, Section 5. The proof below treats truncation derivatives explicitly at the level needed for this estimate. It does not yet bound each diagonal Jacobi coefficient beta_n. No full-theta comparison is proved here.

Fix t in a compact interval J contained in [0,infinity). Let m=2q and 1<=p<=q+1. All constants are uniform in p,q,t, for sufficiently large q. Put L=m-p, so L is comparable to q, and let P_(p,m)^1 be the signed derivative-Hankel determinant of I^m Phi1. Its one-mode Andreief formula is

    P_(p,m)^1(t)=C_(p,m)(t) Z_(p,m)(t),
    C_(p,m)(t)=4^(p(p-1)/2) e^(pt) X^(p+p(p-1)/2)
                  /[2^p p! prod_(j=0)^(p-1) Gamma(L+j)],
    X=pi exp(4t),

with

    Z=integral_(0,infinity)^p prod_i u_i^(L-1) exp(5u_i-X exp(4u_i))
             |Delta(u) Delta(exp(4u))| G_m(u) du,
    G_m(u)=E prod_i(1-u_i/Y),  Y~Gamma(m,1).

The full integral is signed outside a central cube, but the central part is positive and the tail is negligible.

## 1. Translate before differentiating

Write s_i=t+u_i. The factors involving t cancel exactly:

    e^(pt) X^(p+N) exp(-5pt) exp(-4Nt)=pi^(p+N), N=p(p-1)/2.

Thus

    P_(p,m)^1(t)=K_(p,m) integral_(s_i>=t)
       prod_i(s_i-t)^(L-1) w(s_i)
       |Delta(s) Delta(exp(4s))| G_m(s_1-t,...,s_p-t) ds,
    w(s)=exp(5s-pi exp(4s)),

where K_(p,m)>0 does not depend on t. This form prevents the large potential-curvature term from appearing at all.

Choose a fixed upper cutoff S_q=log q+C_J, independent of t, with C_J sufficiently large. On the central domain t<s_i<S_q, every u_i is between 0 and B_q=log q+O_J(1). The factor G_m is positive there for large q. Let Z_c(t) denote this positive central integral including the constant K_(p,m).

The lower-boundary terms vanish in the first two derivatives because L-1>=q-2>2. The upper boundary is fixed in the s variables. If D=sum_i partial/partial u_i, define

    ell(u)=(L-1) sum_i log u_i + log G_m(u).

Differentiating a positive parameter-dependent integral gives exactly

    (log Z_c)'' = E_c[D^2 ell] + Var_c(D ell).

Consequently

    -(log Z_c)'' <= (L-1) E_c sum_i u_i^(-2)
                                  + E_c |D^2 log G_m|.       (A)

## 2. Uniform bounds for the Gamma factor

For u_i in [0,B_q], split its defining Y integral into Y>=m/2, B_q<Y<m/2, and Y<=B_q.

On Y>=m/2, all factors lie in [1-2B_q/m,1], and their product is at least exp(-C B_q). The probability of Y>=m/2 tends to one exponentially. Therefore G_m>=q^(-C), after subtracting the tiny small-Y part.

The absolute small-Y contributions to G_m and to its first two directional derivatives are exponentially small compared with this lower bound. For Y<=B_q use

    |prod_i(1-u_i/Y)| <= (1+B_q/Y)^p,

multiply by Y^(m-1), and use m-p comparable to q. For B_q<Y<m/2 the product is at most 1; Gamma lower-tail probability is exp(-cm), while derivatives remove at most two factors and introduce Y^(-1) or Y^(-2). These contributions remain exp(-cm) times fixed powers of m.

On Y>=m/2, removing k<=2 factors multiplies the integrand by at most (2/m)^k(1-2B_q/m)^(-k). Summing over the (p)_k choices yields

    |D G_m|/G_m <= C p/m <= C,
    |D^2 G_m|/G_m <= C p(p-1)/m^2 <= C.

Hence

    |D^2 log G_m|<=C.                                    (B)

More strongly, freeze all but one u-coordinate. Multi-affinity gives exactly

    G_m(u,v)=A(v)-u H(v),
    A(v)=E prod_j(1-v_j/Y),
    H(v)=E[Y^(-1) prod_j(1-v_j/Y)].

The same split proves 0<=H/A<=C/m, so G_m(u,v)/A(v) lies in [1-C B_q/m,1]. Therefore multiplication by G_m changes each frozen-coordinate probability density by at most a fixed factor, uniformly in all frozen nodes.

The reciprocal-moment lemma from the cited note applies to the remaining density, on the truncated interval as well, and gives

    E_c[u_i^(-2) | all other nodes] <= C/(log q)^2.

Substitution into (A)-(B) yields

    -(log Z_c)'' <= C p(L-1)/(log q)^2 + C
                 <= C q^2/(log q)^2.                     (C)

## 3. Restoring the full determinant, with explicit derivative bounds

The cutoff S_q=log q+C_J is intentionally larger than the minimal cutoff needed for column comparisons. Write alpha=L-1, and F(u)=prod u_i^alpha G_m(u). Expanding G_m gives

    F(u)=sum_(A subset {1,...,p}) (-1)^|A| Gamma(m-|A|)/Gamma(m)
                                      prod_i u_i^(alpha+1_(i in A)).

Here Gamma(m-j)/Gamma(m)<=L^(-j), and alpha>=q-2. For k=0,1,2 and q>=4, every exponent after differentiating k times is nonnegative. Hence, for all u_i>=0,

    |D^k F(u)| <= (Cq^2)^k 2^p prod_i(1+u_i)^(alpha+1).       (E)

Indeed the sum of absolute multinomial derivative coefficients is at most [p(alpha+1)]^k, and summing the remaining subset coefficients costs at most prod_i[1+(1+u_i)/L]<=2^p prod_i(1+u_i).

Since t>=0, we have 0<=u_i=s_i-t<=s_i. Also

    |Delta(s)| <= prod_i(1+s_i)^(p-1),
    |Delta(exp(4s))| <= prod_i exp(4(p-1)s_i).

Using alpha+p=m-1=2q-1 and log(1+s)<=s, (E) bounds the absolute k-th differentiated integrand by

    (Cq^2)^k 2^p prod_i exp(Cq s_i-pi exp(4s_i)).              (F)

Let T=P_(p,m)^1-Z_c. Its domain is s_i>=t, max_i s_i>=S_q. Every boundary term at s_i=t vanishes through two derivatives, because F has a factor u_i^alpha with alpha>=2, and its first derivative also vanishes there. The upper cutoff and the surfaces s_i=S_q are fixed in the translated variables. There are no internal ordered-chamber boundaries: we integrate over the full cube, where Delta(s)Delta(exp(4s)) is a smooth nonnegative product. Thus differentiation under the integral gives the integral of the differentiated density for k<=2.

Retain half the negative exponential for a coordinate attaining s_i>=S_q, and sum over p choices. From (F),

    |T^(k)|/K_(p,m)
       <= p(Cq^2)^k 2^p exp[-(pi/2)exp(4S_q)] H_q^p,
    H_q=integral_0^infinity exp(Cq s-(pi/2)exp(4s)) ds
       <= exp(C' q log q).

The last inequality follows by v=exp(4s) and an elementary Gamma integral. Therefore the numerator is at most exp(-c q^4+Cq^2 log q).

For a lower bound for Z_c/K, restrict each u_i to one of p disjoint ordered intervals of length c/p inside [1/20,1/10], separated by gaps c/p. Each monomial factor is bounded below by exp(-Cq), the pair Vandermondes by exp(-Cp^2 log p), and the volume by exp(-Cp log p). The weight w(t+u) has a uniform positive lower bound on this fixed compact region. The Gamma factor G_m has a fixed positive lower bound there, by the Y>=m/2 argument above. Hence

    Z_c/K_(p,m) >= exp(-Cq^2 log q).

Combining these estimates gives, uniformly for k=0,1,2,

    |T^(k)|/Z_c <= exp(-c' q^4).                              (G)

To pass to logarithmic derivatives, the first two central derivatives have harmless polynomial bounds. Section 2 and the reciprocal moment estimates imply

    |Z_c'/Z_c| <= Cq^2/log q,
    |Z_c''/Z_c| <= Cq^4/(log q)^2.

For the second bound use E(sum 1/u_i)^2<=p sum E(1/u_i^2)<=Cp^2/log^2 q in the formula Z_c''/Z_c=E[D^2 ell+(D ell)^2]. Consequently (G) implies

    |(log P_(p,m)^1)''-(log Z_c)''| <= exp(-c''q^4).

Using the already known positivity of the neighboring first-mode determinants and the exact Toda identity,

    lambda_(p,m)^1=P_(p+1,m)^1 P_(p-1,m)^1/(P_(p,m)^1)^2
                 =-(log P_(p,m)^1)'',

we conclude

    0 < lambda_(p,m)^1 <= C q^2/(log q)^2,          1<=p<=q+1. (D)

## 4. Remaining diagonal problem

Writing

    beta_n^1=(log[P_(n+1,m)^1/P_(n,m)^1])',

Toda gives beta_n'=lambda_n-lambda_(n+1), so (D) controls the derivative beta_n' at scale q^2/log^2 q. This does not by itself control the additive constant beta_n. The direct positive-integral formula bounds (log P_p)' by O(qp/log q), but subtracting the two ranks only gives O(q^2/log q) unless their cancellation is justified. Therefore the desired uniform |beta_n|<=Cq/log q remains an additional assertion; it has not been proved by (D).

Exploratory high-precision data at t=1/16, q<=24, show all beta_n negative, increasing with n, and of the proposed scale, but these finite data are not an asymptotic proof or an input to (D).

## 5. Conditional transfer to the full theta kernel, including the boundary coefficient

This section uses, rather than re-proves, the full/first-mode comparison (1) and the extrapolation bound (10) in `research_source_0.txt`. Assume that the full f=Psi_(2q) has global RR_r, with r>=q+2. Its lower signed determinants are strictly positive on t>0 by the global strictness lemma.

For 1<=p<=q-1, comparison (1) at m=2q bounds each of P_(p-1,m), P_(p,m), P_(p+1,m) above and below by fixed constant multiples of their first-mode counterparts. (Set P_0=1.) Therefore

    lambda_(p,m) <= C lambda_(p,m)^1 <= Cq^2/log^2 q.

For p=q we also need the supercritical numerator P_(q+1,2q). Put n=q+1. The assumed RR_(q+2) and preservation under tail integration make log P_(n,k) concave in the integration index k on k>=2q. Its extrapolation by two steps is

    log P_(n,2n-2) <= 3log P_(n,2n)-2log P_(n,2n+1).

The coefficients here are 3 and -2. Critical comparison (2) transfers the two right-hand values to the first-mode values with an o(1) error, uniformly for t in a fixed compact interval. The moment log-convexity argument in the source then gives

    P_(q+1,2q) <= (8+o(1)) P_(q+1,2q)^1.

For precision, with F(k)=log Gamma(k)+sum_(j=0)^(n-1)log Gamma(k-n+j),

    F(k+1)-2F(k)+F(k-1)=log[k/(k-n-1)],
    F(2n-2)-3F(2n)+2F(2n+1)
       = Delta^2 F(2n-1)+2Delta^2 F(2n)
       = 3log 2+o(1).

This explains the factor 8 and avoids an off-by-one error in the extrapolation coefficients. Combining this upper bound with comparison (1) for P_(q-1,2q) and P_(q,2q) yields

    0<lambda_(q,2q)<=C lambda_(q,2q)^1<=Cq^2/log^2 q.

Thus the full conditional bound, including the Toda boundary coefficient, is

    max_(1<=p<=q) sqrt(lambda_(p,2q)(t)) <= Cq/log q.

The requirement r>=q+2 is essential for the boundary argument as stated. It holds in the proposed fixed-slope contradiction regime m=2q~kappa r, 1<kappa<2. No bound on beta_n is needed to deduce that the complex Jacobi matrix J_q has numerical range and spectrum in the horizontal strip |Im z|<=2Cq/log q: its Hermitian imaginary part is the real symmetric off-diagonal matrix with entries sqrt(lambda_n).

### Weaker boundary input sufficient for the final argument

The factor `8+o(1)` is not needed. It can be replaced by an unspecified fixed constant using only the two-sided bounded comparison (1) at critical levels. This avoids using the sharper convergence-to-one statement (2) or source equation (10).

Fix p=q+1, and put a=2p-2, s=2p, b=2p+1. The RR extrapolation above gives

    log P_(p,a) <= 3log P_(p,s)-2log P_(p,b)
                 <= 3log P_(p,s)^1-2log P_(p,b)^1+5C_0,

where C_0 is the critical comparison constant.

For completeness, the first-mode Gamma-normalized moment sequence can be constructed directly. Fix B=log p, restrict every u_i to [0,B] and the auxiliary Gamma variable Y to [B,infinity), and let

    F(k)=log Gamma(k)+sum_(j=0)^(p-1)log Gamma(k-p+j).

After multiplying the exact first-mode integral by exp(F(k)), its dependence on k is entirely

    (Y prod_i u_i)^(k-p-1).

The remaining density is positive and independent of k:

    exp(-Y) prod_i(Y-u_i)
    prod_i exp(5u_i-X exp(4u_i))
    |Delta(u) Delta(exp(4u))| du dY,

up to a fixed positive prefactor independent of k. Thus the truncated Gamma-normalized values are moments of one positive measure and their logarithms are convex in k. The discarded region Y<=B is uniformly exponentially small relative to the central positive integrand, by the Gamma small-Y estimate in Section 2; the u-tail is exp(-cp^4+Cp^2 log p), by the proof in Section 3 (or the elementary original-variable version). Consequently the normalized *full* first-mode values differ from these moments by relative exp(-cp log p), uniformly for k=a,...,b and t in J.

Convexity extrapolated from s,b to a therefore gives

    3log P_(p,s)^1-2log P_(p,b)^1
       <= log P_(p,a)^1+F(a)-3F(s)+2F(b)+o(1).

The deterministic Gamma combination is exactly

    F(a)-3F(s)+2F(b)
      =log[(2p-1)/(p-2)]+2log[2p/(p-1)],

and is uniformly bounded for p>=4. Hence

    P_(q+1,2q) <= C P_(q+1,2q)^1

with a fixed C. This is all that the boundary curvature bound needs. The full conditional estimate for lambda_1,...,lambda_q therefore depends only on source (1), the exact discrete Toda identity, the established RR strictness/preservation statements, and the elementary first-mode positive-moment construction just given.
