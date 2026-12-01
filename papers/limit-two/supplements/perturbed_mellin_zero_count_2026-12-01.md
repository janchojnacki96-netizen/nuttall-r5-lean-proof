# Conditional perturbed-Mellin zero-count theorem

Date: 2026-12-01. Author: higher_schur_bridge subagent.

This note proves the analytic bridge conditional on two quantitative estimates for the actual critical derivative Hankel family. Those estimates are explicitly recorded below; their derivations and the older comparison results are being audited separately. Consequently this file alone does not establish the limit 2.

## 1. Hypotheses, scales, and conclusion

Write

- `Phi_n(t)=e^t X_n(2X_n-3)e^(-X_n)`, `X_n=pi n^2 e^(4t)`;
- `Phi=sum_n Phi_n`, `I F(t)=integral_t^infty F(v)dv`;
- `f=I^(2q)Phi`;
- `p_q(z;t)` for the monic degree-q polynomial orthogonal for the derivative functional `L_t(z^k)=f^(k)(t)`;
- `psi_q(z;t)=p_q(z;t)/z^q=Q_q(-1/z;t)`.

The polynomial has the form

    p_q(z)=z^q+sum_(l=1)^q (-1)^(l-1)c_(l-1) z^(q-l).

Its coefficients are those of the actual border vector `c=A_q^(-1)v`, not merely a first inverse column. Here `A_q=[h_(i+j+1)]`, `v_i=h_i`, and `h_i=I^(i+1)Phi`.

Assume, on each fixed compact positive interval J, the following estimates for all sufficiently large q, with constants allowed to depend on J:

(H1) Actual polynomial coefficients:

    |c_(l-1)(t)| <= E_q K_q^l/l!,
    E_q <= q^C, K_q <= C q^2/log q, 1<=l<=q.

(H2) All critical recurrence coefficients, including the boundary coefficient:

    0<=lambda_j(t)<=R_q^2, 1<=j<=q,
    R_q<=C q/log q.

The lower determinants used to define these coefficients and `p_q` must be positive. Under hypothetical global weak RR_(q+a+2), the established lower-nonvanishing theorem supplies this condition. The boundary `lambda_q` uses `P_(q+1,2q)` and must not be silently omitted from (H2).

Set

    ell=log log q,
    a=floor(q/sqrt(ell)),
    B=floor(a/sqrt(ell)).

Thus `a=o(q)`, `B=o(a)`, `K_q/a^2=O(ell/log q)->0`, and `K_q/a=o(a)`.

Define the canonical transformed scalar

    g_a(t)=L_q[f^(q+a)](t),
    L_q[y]=W(f,f',...,f^(q-1),y)/W(f,...,f^(q-1)).

The conclusion proved below is: there exists a fixed compact interval J in the positive half-line on which `g_a` has more than a sign-changing zeros for every sufficiently large q satisfying (H1)-(H2).

The exact ECT identity

    W(g_0,...,g_(k-1))=W_(q+k)(f)/W_q(f)

then contradicts weak RR_(q+a+2), because under that hypothesis all the Wronskians on the right for `k<=a+1` are nonzero and the family `g_0,...,g_a` is an extended complete Chebyshev system. Such a system permits at most a zeros for any nonzero member of its span.

## 2. Exact scalar and Mellin formulas

The signs are important:

    g_a=Phi^(a)-(-1)^a sum_(j=0)^(q-1)c_j h_(j-a).

Its derivative part is

    T_a[Phi]=Phi^(a)+sum_(l=1)^a (-1)^(l-1)c_(l-1)Phi^(a-l),

and the remaining terms contain `I^k Phi`, with `k=j-a+1>=1`.

For every fixed `u>1`, the inverse bilateral Laplace representation on `Re z=-u` is

    Phi_n(t)=(2pi i)^(-1) integral M_n(z)e^(zt) dz,
    M_n(z)=-(1+z)/8 * Gamma((5-z)/4)*(pi n^2)^((z-1)/4).

This follows by the substitution `X=pi n^2 e^(4t)` in the bilateral Laplace transform. On the chosen line the sum over n is absolutely convergent. Right tail integration multiplies the transform by `-1/z`. Therefore, with coefficients frozen at the real evaluation point t,

    g_(a,n)(t)=(2pi i)^(-1) integral z^a psi_q(z;t) M_n(z)e^(zt) dz,
    g_a=sum_n g_(a,n).

This formula is exact. It avoids replacing factorial derivative ratios by powers of a.

## 3. Spectral strip, effective root count, and logarithmic derivatives

The derivative Jacobi matrix is

    J_q=diag(beta_0,...,beta_(q-1))+i B_q,

where `B_q` is real symmetric with neighboring entries `sqrt(lambda_j)`. Its imaginary numerical range lies in `[-2R_q,2R_q]`. Every root rho of `p_q` therefore obeys

    |Im rho|<=2R_q.                                      (3.1)

More strongly,

    ||(z I-J_q)^(-1)||_2 <= 1/(|Im z|-2R_q)               (3.2)

whenever `|Im z|>2R_q`. This uses the imaginary part of the quadratic form, and does not require the matrix to be normal or a bound on beta.

From (H1),

    |Q_q(w)|<=E_q exp(K_q|w|), Q_q(0)=1.

Jensen's formula on radii `1/x` and `2/x` gives

    #{rho:|rho|>=x} <= C(log E_q+K_q/x).                 (3.3)

Roots rho=0 contribute zero and need no treatment. Combining (3.3) with the trivial upper bound q and integrating in x yields

    M_q:=sum_rho min(1,|rho|/a)
      <=C[log E_q+(K_q/a)(1+log(aq/K_q))]=o(a).         (3.4)

If the displayed `K_q` upper bound is not the chosen exact parameter, simply enlarge it to `C q^2/log q`; then `aq/K_q>1` for large q and the formula applies.

On any fixed bounded z-region with `|Im z|>=c>0`, the multiplier `psi_q(a z;t)` is nonzero for large q. Its logarithmic derivatives satisfy

    |d_z^k log psi_q(a z;t)|<=C_k M_q, k>=1.             (3.5)

For small roots, expand `log(1-rho/(az))`; for large roots use (3.1), which bounds `|az-rho|` below by a fixed multiple of a. Each kth derivative contributes at most `C_k min(1,|rho|/a)`.

At `z=i v` with a fixed positive v, each factor

    1-rho/(i a v)

has positive real part for large q. The sum of its principal logarithms defines a canonical logarithm of the multiplier, continuous in t even when roots coincide or exchange labels. The total argument has absolute value at most `C M_q`. Also

    exp(-C q R_q/a)<=|psi_q(i a v;t)|
                           <=E_q exp(K_q/(av)).         (3.6)

Both logarithms are `o(a)` with the chosen scales.

Finally the exact orthogonal-polynomial Toda flow is

    partial_t p_q(z;t)=lambda_q(t)p_(q-1)(z;t).

Indeed, differentiating the orthogonality relations shows that the derivative has only a degree-(q-1) component, with coefficient `-h_q/h_(q-1)=lambda_q`. The cofactor formula gives

    partial_t log psi_q(z;t)
      =lambda_q(t)[(z I-J_q)^(-1)]_(q-1,q-1).            (3.7)

Consequently, in the same scaled regions,

    |partial_t d_z^k log psi_q(a z;t)|
      <=C_k R_q^2/a=o(a), k>=0.                        (3.8)

The z derivatives here follow by differentiating the resolvent and using (3.2). No derivative of lambda_q and no bound on beta_j is used.

## 4. Integral tails and high correction orders are negligible

Let `r_0=pi/8`. For `1<=k<=q` and `t>=0`, the standard scalar theta bound gives

    I^k Phi(t)<=C(log q)^k/k!.                          (4.1)

To see this uniformly, split its defining integral at `log q`. On the initial part use a fixed upper bound on Phi; on the remaining part use `Phi(t+u)<=C exp(-c e^(4u))` and absorb `u^(q-1)` in half the exponential. The latter part is exponentially smaller than the displayed bound.

Using `(a+k)!>=a!k!` and the elementary Bessel-series bound,

    sum_(j>=a)|c_j| I^(j-a+1)Phi
      <=C E_q K_q^a/a! * exp(2sqrt(K_q log q)).          (4.2)

Relative to

    A_a=a^(3/2) a! r_0^(-a),

the logarithm of the right side is at most

    Cq+a log(C K_q/a^2)
      =-(1+o(1)) q sqrt(log log q).                    (4.3)

Thus the entire integrated-tail part is negligible, without relying on cancellation.

Fix any radius `r<r_0`. On every fixed positive compact J the sum of complex-circle maxima of the individual theta modes is bounded:

    sum_n sup_(t in J,|z-t|=r)|Phi_n(z)|<=C_(J,r).

Cauchy's estimate therefore gives a uniform bound on the sum of absolute derivatives. Since `(a-l)!/a!<=(e/a)^l`, the derivative corrections with `l>B` have total magnitude at most

    C E_q A_a exp(C_r a)
          sum_(l>B)(C_r K_q/a)^l/l!.

The Poisson-tail estimate makes this

    A_a exp(-(1+o(1))q).                               (4.4)

Indeed `B~q/log log q`, `K_q/a=O(q sqrt(log log q)/log q)`, and
`B log(Ba/(C K_q))=(1+o(1))q`. This estimate applies to the sum of absolute contributions from all modes.

## 5. All far modes are negligible after the correction

This uses the already established unperturbed derivative contour bound from `Granica_2_dalsza_proba_2026-12-01.tex`: for each fixed delta>0 sufficiently small and each fixed positive J, modes with

    |log(X_n/(h a_*))|>=delta, a_*=2/pi,

have total absolute h-th derivative at most

    C h^C h! r_0^(-h) exp(-gamma h),                    (5.1)

uniformly for t in J. The positive constants may depend on J and delta. The older proof supplies an exponential gap, not just an unspecified little-o estimate: use fixed Cauchy radii on either side of pi/2 in the w variable; the high-mode tail has an additional Gaussian decay in n.

Classify a mode as far when

    |x_n(t)|>=delta,
    x_n(t)=log(X_n/(a a_*)).

For every retained correction `l<=B`, its derivative order `h=a-l` satisfies `h/a->1`, and

    log(X_n/(h a_*))=x_n+log(a/h).

Hence all such far modes remain outside `delta/2` for large q. Applying (5.1) and summing the retained coefficient weights gives

    total retained far contribution
      <=A_a exp(-gamma a+o(a)),                        (5.2)

because

    sum_(l<=B)(C K_q)^l/[l!(a)_l]
       <=exp(C K_q/a)=exp(o(a)),

and `B=o(a)`. Combining (4.2), (4.4), and (5.2) handles the whole far-mode contribution. No Mellin estimate at low-frequency saddles of small modes is being asserted or needed.

## 6. Uniform perturbed saddle expansion for the near modes

For a near mode put `X_n=a a_* e^x`, with `|x|<=delta`, and scale the Mellin variable by `zeta=a z`. Stirling's formula for Gamma gives the base phase

    S(z,x)=log z-(z/4)log(-z/(4a_*e^x))+z/4.            (6.1)

The logs are chosen on the respective upper and lower neighborhoods. At x=0 the two saddles are `z_+=i8/pi` and `z_-=conjugate(z_+)`. The branches are conjugate. On the imaginary axis,

    Re S(i y,0)=log|y|-pi|y|/8,

with precisely these two strict maxima. The saddle values reproduce the Cauchy phase in the earlier note: if `w e^w=-1/(a_*e^x)`, then `z=4/w` and

    S(z(x),x)=log 4-1+1/w-log w.

In particular, writing `R=pi/2`,

    Re S(z(0),0)=log(8/pi)-1,
    H_0'(0)=0,
    H_0''(0)=-1/(1+R^2),
    Im S_x(z(0),0)=+-1/R.                             (6.2)

Choose one saddle sign, say the upper one, and normalize the multiplier at `z_+`. Put

    ell_q(z,t)=log psi_q(a z;t)-log psi_q(a z_+;t),
    S_q(z,x,t)=S(z,x)+ell_q(z,t)/a.

By (3.5), this is an `o(1)` perturbation in every fixed finite z derivative of the phase. By (3.8), its partial t derivatives are also `o(1)` uniformly. The implicit-function theorem gives a unique perturbed saddle `z_q(x,t)` near the original one, with

    z_q-z_base=O(M_q/a)=o(1),
    partial_t z_q=O(R_q^2/a^2)=o(1)                  (x fixed).

Define

    F_q(x,t)=S_q(z_q(x,t),x,t),
    H_q(x,t)=Re F_q(x,t).

The near-mode expansion has the form

    g_(a,n)(t)
      =2 e^t a^(a+2) |psi_q(a z_+;t)| exp(a H_q(x,t))
          [Re{A_q(x,t) exp(i Theta_q(x,t))}+o(1)],     (6.3)

where one may instead absorb `arg A_q` into `Theta_q`. The amplitude is bounded above and below by fixed positive constants in modulus; the remainder is uniform in `|x|<=delta`, t in J, and q. The phase includes `a Im F_q` and the canonical argument of `psi_q(a z_+;t)`. The label `A_q` in this paragraph denotes a scalar saddle amplitude, not the critical matrix.

For completeness, the contour underlying (6.3) is safe in the presence of the order-(q-a) pole at zero. Starting from the left vertical line, use the imaginary axis away from zero and a LEFT semicircular indentation of radius `b a`, for a fixed sufficiently small b. This does not cross zero. On the indentation,

    Re S(z,x)<=log b+O(b|log b|+b delta),

which has a fixed gap below the saddle maxima. Every point on this contour has `|zeta|>=ba`; hence (H1) bounds the multiplier by `exp(o(a))`. Outside fixed neighborhoods of the two saddles, the unperturbed phase has a fixed exponential gap. Small local contour deformations through the perturbed saddles cross no gamma pole, because they take place at imaginary heights comparable to a. Estimate (3.6) prevents the normalization from being exponentially smaller than the neglected pieces. Taylor expansion on neighborhoods of radius `a^(-2/5)` gives uniform Gaussian asymptotics: the cubic error is `O(a^(-1/5))`; outside these neighborhoods the loss is `exp(-c a^(1/5))`. The normalized phase has uniformly bounded finite derivatives, so all these statements are uniform. The remaining Stirling amplitude is smooth and nonzero there, with error `O(1/a)`.

The conjugate lower saddle supplies the conjugate leading term, proving the real oscillatory form (6.3). This verifies the global contour step only for the near modes; section 5 separately handles all other modes.

## 7. Moving common peak and phase speed

The envelope identity at a saddle is exact:

    partial_x F_q=z_q/4.

Hence `H_q''` is uniformly close to `-1/(1+R^2)` near zero. Shrink delta so there are fixed `c_-`, `c_+` with

    0<c_-<=-H_q''<=c_+, c_+/c_-<2.                    (7.1)

There is a unique maximum at `x=x_*(t)` with

    x_*(t)=o(1), x_*'(t)=O(R_q^2/a^2)=o(1).           (7.2)

The latter bound follows by differentiating `H_q'(x_*(t),t)=0`; its denominator is bounded away from zero by (7.1), and the numerator is controlled using (3.8).

Along a physical mode `x=x_n(t)`, where `x_n'=4`, the derivative of the full complex exponent, including the normalization, equals

    a z_q(x_n(t),t)+partial_t log psi_q(a z_q;t).      (7.3)

The implicit saddle derivative cancels. Equation (3.8) shows that the second term is `o(a)`. Derivatives of the nonzero saddle amplitude contribute only `O(1)+o(1)`: differentiating its Hessian factor uses the mixed t-z bounds (3.8), not any derivative of lambda. Thus, for the upper saddle, the full phase has uniform speed

    d_t Theta_(a,n)(t)=(4/R+o(1))a.                   (7.4)

Equation (7.4) is asserted only on the windows used below, where
`x=x_*(t)+O(1/sqrt(a))=o(1)` uniformly. On the whole fixed near region
`|x|<=delta` the corresponding coefficient is `4/R+O(delta)+o(1)`.
The sign depends on the chosen saddle. Its absolute value and monotonicity are what matters. The phase here includes the argument of the nonzero saddle amplitude in (6.3), so that the leading real term is its positive modulus times the cosine of this full phase.

At the common peak, the logarithm of the leading envelope relative to `A_a` is `o(a)` uniformly on J. This follows from (3.6), `x_*=o(1)`, and convergence of the normalized phase. Consequently the far-mode errors in section 5 remain negligible even if the common envelope is small.

## 8. Relative domination on disjoint windows

Choose `theta=1/2`. For n in the range chosen below define the moving window

    W_n={t: |x_n(t)-x_*(t)|<=theta/n}.

Its center is a uniform `o(1)` displacement of

    t_n^0=(1/4)log(2a/(pi^2 n^2)).

In the increasing coordinate `4t-x_*(t)`, consecutive centers are separated by `2log(1+1/n)` and their halfwidths are `theta/n`. Thus the windows are disjoint for all large q, because theta<1.

At a fixed t in W_n write `y=x_n-x_*`. For another mode j,

    x_j-x_*=y+2log(j/n).

If both modes lie in the near region, choose delta so small that

    |2log(j/n)|>=1.5 |j-n|/n.

As `|y|<=0.5/n`, this gives `|x_j-x_*|>=|j-n|/n`. Taylor's theorem and (7.1) then imply the RELATIVE envelope loss

    H_q(x_j,t)-H_q(x_n,t)
      <=-c (j-n)^2/n^2, j!=n.                        (8.1)

For example, the upper bound is
`-(c_-/2)(j-n)^2/n^2+(c_+/8)n^(-2)`, and `c_+/c_-<2` gives a fixed negative multiple of `(j-n)^2/n^2`.

The smooth saddle amplitudes have a bounded ratio. Hence the sum of absolute neighboring contributions relative to the n-th envelope is at most

    C sum_(l!=0) exp(-c a l^2/n^2).                   (8.2)

Choose a fixed eta_max>0 sufficiently small so that the last expression is, say, below one eighth whenever `n<=eta_max sqrt(a)`. This choice is independent of the lower index cutoff. The relative comparison is essential: a crude absolute Gaussian estimate would lose uniformity when the lower cutoff is very small.

There is no circular dependence on the eventual interval J in this choice. After factoring out the common `e^t`, the limiting Stirling saddle amplitude is a function of x alone. On every fixed J the normalized perturbation converges to zero, so the eventual bounds on the amplitude ratio and on the two Gaussian curvatures can be chosen from this same limiting amplitude on `|x|<=delta`. Those bounds depend on delta alone. The threshold in q can depend on J. One may therefore first choose eta_max from these bounds, then choose J from eta_max and L, and finally enlarge the q threshold using the constants in (H1)-(H2) for that fixed J.

Now fix a large constant L and put

    eta_min=eta_max exp(-2L),
    eta_min sqrt(a)<=n<=eta_max sqrt(a).

All the windows lie in one fixed compact positive interval J once eta_max is small; enlarge J by a fixed margin before applying the hypotheses. On these windows the n-th envelope is at least the common peak envelope times

    exp(-C/eta_min^2),

a tiny but fixed positive factor. Uniform saddle errors are therefore negligible for sufficiently large q. Sections 4-5 make all remaining contributions negligible as well. At points where the n-th phase is an integer multiple of pi, the full `g_a` therefore has the same alternating sign as that dominant mode.

## 9. Counting more than a zeros

The coordinate `y=x_n(t)-x_*(t)` has derivative `4+o(1)`. A complete window has t-length

    (theta/(2n))(1+o(1)).

By (7.4), its phase variation is

    (2theta/R+o(1)) a/n.

The number of successive alternating sign samples, and hence the number of sign-changing zeros within that window, is at least

    (2theta/(pi R)+o(1)) a/n-O(1).                    (9.1)

All errors are uniform in the indicated n range. Summing over the disjoint windows uses

    sum 1/n = log(eta_max/eta_min)+o(1)=2L+o(1),
    number of windows=O(sqrt(a)).

It yields at least

    (4theta L/(pi R)+o(1))a-O(sqrt(a))                (9.2)

sign-changing zeros. For theta=1/2 and R=pi/2, the leading coefficient is `4L/pi^2`. Taking, for example, L=10 makes it greater than 1 with a fixed margin. This proves the claimed zero count.

## 10. What is and is not established by this note

Given (H1) and (H2), the bridge to a contradiction is analytic and uses only the explicitly stated older exponential far-mode estimate. The dangerous low-frequency Mellin sector is handled by truncating the derivative correction and bounding the integrated tails, so no unverified global mode-by-mode saddle claim is used.

To apply this theorem to full theta, one must separately validate:

1. the actual border coefficient estimate (H1), including the Geronimus scalar and its transfer from first mode under the hypothetical RR assumption;
2. the recurrence estimate (H2) through the boundary index j=q, including all full-theta determinant comparisons used for it;
3. the previously established lower-nonvanishing and ECT hypotheses under weak global RR;
4. the positive canonical-weight comparisons and the one-step extrapolation estimate in `research_source_0.txt` on which those coefficient bounds depend.

No bound on any beta_j is needed. No Riemann hypothesis is assumed. The analytic implication above should not be advertised as an unconditional proof until these inputs have been independently audited.

## Appendix A. Independent audit of the actual coefficient bound (H1)

This appendix checks the reduction of (H1) to the separately proved critical column comparisons, the first-mode column estimates, and the coarse fixed-deficit comparison. It does not use (H2) or the new zero-count theorem.

Let `C_q(x)=sum_(j<q)(A_q^(-1))_(j0)x^j`, `D_q=C_(q+1)-C_q`, and `b_q=|C_q(0)|`. The exact Geronimus identity is

    Q_q(x)=D_q(x)/D_q(0)-beta_q x C_q(x),
    beta_q=(-1)^q P_(q+1,2q+1)/P_(q,2q+1),
    b_q=P_(q-1,2q)/P_(q,2q).

The first identity is proved in `higher_schur_bridge_2026-12-01.md`; exact rational checks for q=1,...,4 also verified it, but are not used in the proof. Notice that `A_(q+1)` is a critical matrix for the integration level `2q+2`. It is not a supercritical matrix at level `2q`.

Assume only RR_(q+2) at level 2q. It persists at 2q+1, so the coarse deficit-one bound at rank q+1 yields

    P_(q+1,2q+1) <= C P1_(q+1,2q+1).

The other three determinants in `|beta_q|b_q` are on or above their critical levels. Applying their two-sided constant comparisons therefore gives

    |beta_q|b_q <= C |beta_q^1|b_q^1.                         (A.1)

For the first mode the already proved Cramer sign says that the actual border coefficient `c_0^1` is strictly positive. Write `d_1^1=[x]D_q^1(x)/D_q^1(0)`. First inverse-column cofactor signs give

    d_1^1<0,
    beta_q^1 C_q^1(0)<0.

Taking the coefficient of x in the Geronimus identity gives exactly

    c_0^1=|d_1^1|-|beta_q^1|b_q^1.

Consequently

    |beta_q^1|b_q^1 < |d_1^1| <= q^C K_q.                     (A.2)

For the last estimate, apply the first-mode normalized column bounds at q and q+1, noting that their constant coefficients have opposite signs. Thus `|D_q^1(0)|=b_q^1+b_(q+1)^1`, and normalization of the difference costs no unknown inverse amplitude.

The same critical first-column comparison transfers those normalized estimates to full theta. Uniformly for both q and q+1,

    |[x^j]C_q(x)|/b_q <= q^C K_q^j/j!.

The opposite signs of `C_q(0)` and `C_(q+1)(0)` also hold for full theta. The triangle inequality and `|D_q(0)|=b_q+b_(q+1)` therefore give

    |[x^j]D_q(x)/D_q(0)| <= q^C K_q^j/j!.

Combining these estimates with (A.1)-(A.2) and the Geronimus identity yields

    |c_j| <= q^C K_q^(j+1)[1/(j+1)!+1/j!]
           <=q^C (2K_q)^(j+1)/(j+1)!.

All products of polynomial prefactors can be absorbed into a new `q^C`; there is no factor exponential in q from this reduction. Replacing K_q by 2K_q preserves its required scale `Cq^2/log q`.

The assumption used here is only RR_(q+2). The boundary-curvature estimate (H2) uses the same rank assumption. The ECT contradiction later assumes RR_(q+a+2), which contains this smaller-rank hypothesis. Thus neither (H1) nor (H2) is being inferred from the oscillation conclusion they are used to prove.
