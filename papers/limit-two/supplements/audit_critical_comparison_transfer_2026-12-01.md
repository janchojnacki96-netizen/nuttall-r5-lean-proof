# Audit of canonical-minor and tail transfer, and fixed-deficit extrapolation

## Audit verdict and scope

I found no counterexample or algebraic failure in the arbitrary-column canonical transfer or frozen-polynomial tail argument. The transfer is valid once the initial-Wronskian estimate in research_source_0.txt is established with its stated uniform norm margin. This note audits the subsequent steps; the symmetric-power normalization is being independently checked by the root agent.

Two qualifications matter:

* The arbitrary-column extension requires an endpoint-normalization argument. It does not follow from initial Wronskians alone for an arbitrary unnormalized basis. Here it is valid because the full and first-mode R families coincide identically on (0,a_2), and their canonical lower integration constants vanish.
* The stronger 1+o(1) determinant comparison from the large-node argument must not automatically be assigned to gapped column cofactors. Their canonical integration domains can extend down to zero. The uniform exp(+-C) comparison is valid and suffices for the current argument.

For fixed deficits h, only that coarse exp(+-C) comparison is needed. The positive Gamma-moment argument below proves the required P_(p,2p-h)<=C_h P1_(p,2p-h) under RR_(p+1), without using the large-node improvement at all.

## 1. Canonical weights and endpoint normalization

Consider the full and one-mode families

    f_j=R_(L+j),       f_j^1=R^1_(L+j),       0<=j<q,

where L>=q and, for the critical inverse-column application, L=q. Let

    W_k=W(f_0,...,f_(k-1)),    W_0=1,
    w_1=W_1,
    w_k=W_k W_(k-2)/W_(k-1)^2,     k>=2.

Use the analogous definitions for the one-mode family. Assume the already-derived Wronskian comparisons and strict signs on (0,B), with the highest Wronskian interpreted almost everywhere if necessary.

The full and one-mode functions are identical for 0<u<a_2=(log 2)/2. Near zero, each has the expansion

    f_j(u)=u^(L+j-1)/Gamma(L+j) + O(u^(L+j)).

Successively dividing by the first function and differentiating therefore gives the same zero initial conditions for all lower canonical derivatives of the jth basis function. All later canonical weights have finite positive limits at zero; these are obtained from the displayed distinct vanishing orders. Consequently both bases have the normalized iterated-integral representation

    f_j(u)=w_1(u) integral_0^u w_2(v_2)
                     integral_0^(v_2) w_3(v_3) ...
                     integral_0^(v_j) w_(j+1)(v_(j+1)) dv_(j+1)...dv_2.

For j=0 the right side is w_1. No additional triangular change of basis or initial constants are present. This is the required normalization point for comparing arbitrary column subsets.

## 2. Arbitrary column minors

Let 0<=j_1<...<j_p<q and 0<u_1<...<u_p<B. There is a common positive iterated-integral representation for

    det[f_(j_b)(u_a)]_(a,b=1)^p

and the analogous one-mode minor. A direct induction proves it:

1. Divide out w_1 from each row.
2. If the selected columns include the constant column, subtract adjacent rows and expand along that column. The remaining integrations lie between adjacent nodes.
3. If the smallest selected column is positive, apply continuous Cauchy-Binet to the integrations from zero. The determinant of the indicator kernels is 0 or 1 on ordered integration nodes.
4. Repeat with the next canonical weight.

At level k the number of copies of w_k is exactly the number of selected indices at least k-1, and is at most q-k+1. The domain depends only on the nodes and column indices, so is identical for the two families. In particular every such minor is strictly positive.

If |log(W_k/W_k^1)|<=E_k uniformly on the central interval, then

    |log(w_k/w_k^1)| <= E_k+2E_(k-1)+E_(k-2),

with E_0=E_(-1)=0. Thus the log ratio of any node minor has absolute value at most

    D <= sum_(k=1)^q (q-k+1)[E_k+2E_(k-1)+E_(k-2)]
       <=4 sum_(k=1)^q (q-k+1)E_k.                              (1)

For the critical family, the source estimate has the form

    E_k <= C rho^(q-k) + C eta_q exp[-c(q-k)/B],
    eta_q B^2=o(1),    0<rho<1.

The two weighted geometric sums in (1) are O(1) and O(eta_q B^2), respectively. Therefore D=O(1) uniformly in the chosen column subset, including every first-column cofactor.

This verifies the exp(+-C) cofactor comparison. It does not prove a 1+o(1) comparison for arbitrary subsets: step 3 can introduce integration nodes below the smallest original node.

## 3. Regularity at knots

For a truncated power R_j, derivatives through order j-2 are continuous and locally absolutely continuous; derivative j-1 exists almost everywhere and may jump at the knots a_n. Since L>=q, every function in the family has continuous derivatives through order q-2. Hence W_k is continuous for k<=q-1, and W_q exists almost everywhere.

The uniform norm margin for the transformed initial-Wronskian matrices gives a strict nonzero determinant bound on both sides of each positive knot. The triangular normalizing transformations are continuous and invertible at a fixed u>0. Therefore the continuous lower Wronskians retain strict signs at the knots. The highest Wronskian need only have its strict sign almost everywhere.

On each compact subinterval away from zero, the positive lower Wronskians are bounded away from zero. The quotients and derivatives in the canonical reduction consequently have the necessary local absolute continuity, so the fundamental theorem of calculus used above remains valid across knots. Near zero the families are ordinary one-mode polynomials and the normalization is explicit. No unjustified differentiation of a delta mass is required: at the critical corner the largest derivative corresponds to R_1, a step function, not its distributional derivative.

## 4. Frozen-polynomial tail audit

For a column subset of R_q,...,R_(2q-1), freeze all nodes except u. The determinant is exactly

    F(u)=sum_(a_n<u) n^(-1/2) P(u-a_n),                         (2)

for one polynomial P of degree at most 2q-1. The coefficients of P depend on the frozen nodes but not on n. Equation (2) follows by expanding the determinant along its unfrozen row and using the same coefficients for each shifted one-mode polynomial.

Choose a fixed interval J=[a,b] strictly inside (0,a_2). There F=P. If P is identically zero, so is F everywhere by (2). Otherwise factor P=c prod(u-z_k) and set

    M=|c| prod_k(1+|z_k|) prod_frozen_j(1+exp(4v_j)).

The means on J of

    log(|u-z|/(1+|z|)),
    log(|exp(4u)-exp(4v)|/(1+exp(4v)))

have uniform finite lower bounds over all complex z and real v>=0. Logarithmic singularities on J are integrable; roots and v outside a bounded set have a direct uniform lower bound. Jensen therefore proves

    integral_J |F(u)| prod_j|exp(4u)-exp(4v_j)|
                      exp(5u-Xexp(4u))du
       >= M exp(-Cq-Xexp(4b)).                                  (3)

For u>=0 and 0<=a_n<=u,

    |P(u-a_n)| <= |c| prod_k(1+|z_k|)(1+u)^(2q-1),
    sum_(a_n<u)n^(-1/2)<=2exp(u),
    |exp(4u)-exp(4v_j)|<=exp(4u)(1+exp(4v_j)).

Thus the outside-u integral divided by (3) is at most

    exp(Cq+Xexp(4b))
      integral_B^infinity (1+u)^(2q-1)
          exp((4p+2)u-Xexp(4u))du
       <=exp(C' q log q-X[exp(4B)/2-exp(4b)]).                  (4)

The last step uses log(1+u)<=u, extracts half the negative exponential at B, and evaluates the remaining majorant as a gamma integral. Choosing

    B=(1/4)log(C_0 q log q)

with sufficiently large fixed C_0 makes (4)<=eta_q=exp(-c q log q), uniformly in frozen nodes, omitted column, and X>=pi. Enlarging C_0 changes B only by a fixed additive constant, preserving the asymptotic central estimates.

Integrate all frozen nodes over their full ranges. The reference integral in (3) need not have all frozen nodes inside the central cube: its absolute integral is still a subset of the full absolute mass. A union bound gives

    outside absolute mass <=p eta_q*(total absolute mass).

If C denotes the central positive mass and O the outside absolute mass, then total absolute mass=C+O. Hence

    O<=p eta_q C/(1-p eta_q).

For large q the full signed integral is positive and differs from C by a relative O(p eta_q). Apply this separately to theta and the one-mode integrals. Their central exp(+-C) comparison therefore extends to the full integrals.

The same proof works for a family R_L,...,R_(L+p-1) with L=p+O(1), since its maximal polynomial degree is 2p+O(1). This extension is used next for the one-mode determinants at fixed deficits.

## 5. Exact positive moment normalization near m=2p

Fix h>=1 and let m range over the integers 2p-h,...,2p+1. Choose one common B=(1/4)log(C_0 p log p), with C_0 sufficiently large for all those finitely shifted families. Set L=m-p, and use the exact first-mode formula

    P1_(p,m)(t)= C_p(t)/prod_(j=0)^(p-1)Gamma(m-p+j)
       * integral prod_i u_i^(m-p-1)exp(5u_i-Xexp(4u_i))
          Delta(u)Delta(exp(4u)) G_(p,m)(u)du,

where

    C_p(t)=4^(p(p-1)/2)exp(pt)X^(p+p(p-1)/2)/(2^p p!),
    G_(p,m)(u)=E prod_i(1-u_i/Y),     Y~Gamma(m,1).

The factor C_p is independent of m.

On the central cube u_i<=B, split the Gamma integral at Y=B. The retained part is positive, and

    G_+(u) >= (1-2B/m)^p Pr(Y>=m/2) >= (1/2)exp(-CB).            (5)

The Gamma probability estimate is uniform here; for example Chebyshev gives a fixed positive lower bound for sufficiently large m. The omitted part has absolute value at most

    [1/Gamma(m)]integral_0^B y^(m-p-1)prod_i|y-u_i|dy
       <= B^m/[(m-p)Gamma(m)].                                  (6)

Because B=O(log p), m=2p+O_h(1), the ratio of (6) to (5) is exp(-c p log p). This comparison is pointwise in the u variables and independent of t.

The frozen-polynomial tail bound from Section 4 controls the omitted u region by the same type of relative error. Therefore, uniformly in the displayed finite range of m,

    P1_(p,m)(t)=C_p(t)exp[-F_p(m)] Z_p(m;t)(1+theta_m),
    |theta_m|<=exp(-c p log p),                                  (7)
    F_p(m)=log Gamma(m)+sum_(j=0)^(p-1)log Gamma(m-p+j),

where Z_p is the exactly positive integral

    Z_p(m;t)=integral_(0<u_i<B,Y>B)
       [Y prod_i u_i]^(m-p-1) dnu_(p,t)(u,Y),                   (8)

with the m-independent positive measure

    dnu_(p,t)=exp(-Y)prod_i(Y-u_i)
       prod_i exp(5u_i-Xexp(4u_i))
       Delta(u)Delta(exp(4u)) du dY.

The product of Vandermondes is nonnegative on the full cube, including unordered nodes. The factor prod(Y-u_i) is strictly positive in this domain. All moments near the required real m values are finite.

Thus log Z_p(m;t) is convex in real m by Holder's inequality. This is an exact convexity assertion for the retained measure; (7) specifies the error when it is transferred to the original determinant. In particular there is no assumption of convexity for a signed measure.

## 6. Coarse fixed-deficit upper bound under RR

Assume the full kernel is RR_(p+1) at level a=2p-h. Integration preserves this through all larger levels. The signed Jacobi identity gives

    P_(p,m)^2-P_(p,m-1)P_(p,m+1)
       =P_(p+1,m+1)P_(p-1,m-1)>=0

for the intermediate levels needed below. Therefore log P_(p,m)(t) is discretely concave wherever all relevant determinants are positive. Put s=2p, b=2p+1. The resulting extrapolation is

    log P_(p,a) <= (h+1)log P_(p,s)-h log P_(p,b).                (9)

Note the coefficient h here: when changing the endpoints from those used in source0 equation (9) to s=2p,b=2p+1, the old lambda=(h+ell)/ell must be replaced by (s-a)/(b-s)=h. This is a notational correction in reusing that argument, and its displayed conclusion (10) has the correct h(h+1)/2 factor.

Use only the coarse critical/above-critical comparison

    |log[P_(p,s)/P1_(p,s)]|<=C,
    |log[P_(p,b)/P1_(p,b)]|<=C.                                (10)

It costs at most (2h+1)C in (9). Convexity of log Z_p and (7) then give

    log[P_(p,a)/P1_(p,a)]
       <= (2h+1)C + F_p(a)-(h+1)F_p(s)+hF_p(b)
          +O_h(exp(-c p log p)).                              (11)

Exactly,

    F_p(m+1)-2F_p(m)+F_p(m-1)=log[m/(m-p-1)].                   (12)

The F difference in (11) is a positive weighted sum of h such second differences, with weights h,h-1,...,1 and total h(h+1)/2. For fixed h, (12) is bounded by an absolute constant for large p. More precisely that difference is

    [h(h+1)/2]log 2+O_h(1/p).

Thus

    P_(p,2p-h)(t)<=C_h P1_(p,2p-h)(t),                        (13)

where C_h is independent of p and t in the comparison range. No 1+o(1) full-theta comparison is used.

### Zeros under weak RR

To justify the logarithms without importing an unproved strict-RR lemma, each relevant P_(p,m)(t) is real analytic and not identically zero. If it were identically zero, the analytic functions f,f',...,f^(p-1), f=I^m Phi, would have identically zero Wronskian and would be linearly dependent over constants. (For analytic functions this follows by putting their Taylor series into a basis of distinct leading vanishing orders.) Hence f would solve a nontrivial constant-coefficient ODE and be an exponential polynomial. Its nonzero superexponential decay as t tends to infinity excludes that possibility.

Therefore the zeros of each such determinant are isolated. Off the union of the finitely many relevant zero sets, weak RR makes all determinants strictly positive, so the argument above applies. Inequality (13) extends to the excluded t values by continuity.

## Final audit assessment

The canonical transfer, knot handling, arbitrary-column tail transfer, and fixed-h moment extrapolation have complete routes with no unresolved analytic step identified here. Their remaining input is the uniform initial-Wronskian comparison derived from the symmetric-power normalization and trace-norm estimates. In particular no stronger comparison for arbitrary gapped minors, and no global positivity for a below-critical full-theta R family, has been smuggled into (13).
