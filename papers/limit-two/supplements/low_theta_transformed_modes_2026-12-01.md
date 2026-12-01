# Cauchy bounds for transformed low, intermediate, and high theta modes

## Scope

This note proves bounds for the derivative part of the frozen-coefficient transform used in the higher Schur argument. It does not estimate the integral tail of that transform, which is treated separately, and does not establish a lower bound or a sign for the remaining saddle band.

Fix a compact real t interval J=[t_min,t_max] and set

    X_min=pi exp(4t_min),    X_max=pi exp(4t_max),
    Phi_n(z)=exp(z) (pi n^2 exp(4z))
                     (2pi n^2 exp(4z)-3) exp(-pi n^2 exp(4z)).

Each individual Phi_n is entire. The infinite theta series is only used on compact disks contained in |Im z|<pi/8, where the estimates below prove its uniform absolute convergence.

Assume coefficients c_j=c_j(q,t), frozen at the real evaluation point t, satisfy

    |c_j| <= q^C K^(j+1)/(j+1)!,       0<=j<q,
    K <= C_K q^2/log q.                                               (1)

Define the derivative transform, for integer 1<=a<q,

    T_a[F](t)=F^(a)(t)
               +sum_(ell=1)^a (-1)^(ell-1)c_(ell-1)F^(a-ell)(t).      (2)

The coefficients are not differentiated in (2). The absolute-value bounds are unaffected by any alternative sign convention for those terms.

The intended order is

    a=floor(q/sqrt(log log q)).                                      (3)

In particular a tends to infinity, a<q, log q=o(a), and

    K/a^2=O(log log q/log q)=o(1).                                   (4)

## 1. Two exact Cauchy convolution estimates

If F is analytic on a closed disk |z-t|<=R and M_F(R)=max|F(z)| there, Cauchy's inequality gives

    |F^(k)(t)| <= k! M_F(R) R^(-k).

For 0<=ell<=a,

    (a-ell)!/a! <= (e/a)^ell.                                       (5)

For ell>0, one proof is

    log[a!/(a-ell)!]
      >= integral_(a-ell)^a log x dx
      >= ell(log a-1),

with 0 log 0 interpreted as zero. Consequently (1)-(2) imply

    |T_a[F](t)|
      <= (1+q^C) a! R^(-a) M_F(R) exp(eKR/a).                      (6)

This is the useful estimate when R is fixed or grows slowly and K/a^2 is small.

A second bound uses (a-ell)!<=q^(a-ell), valid for a<=q:

    |T_a[F](t)|
      <= (1+q^C) (q/R)^a M_F(R) exp(KR/q).                        (7)

The finite exponential sums in these derivations are bounded by the full exponential series. Both (6) and (7) are valid regardless of cancellation among the terms of (2).

## 2. Polynomially low modes

Fix alpha<1/2, let N<=q^alpha, and put

    F_N(z)=sum_(n=1)^N Phi_n(z).

For any R>0 define Y=X_max N^2 exp(4R). On |z-t|<=R,

    |pi n^2 exp(4z)|<=Y,
    |exp(-pi n^2 exp(4z))|<=exp(Y).

Thus, for Y>=1,

    M_(F_N)(R) <= C_J N exp(R)Y^2 exp(Y).                         (8)

Choose

    R=(1/4)log[q/(X_max N^2)].                                    (9)

For large q this is positive, Y=q, and R>=c_alpha log q. Also R<=C_J log q and (8) gives log M_(F_N)(R)<=q+O_J(log q). Combining (7), (9), and K<=C_K q^2/log q yields

    |T_a[F_N](t)|
      <= exp(C_(alpha,J) q) (q/log q)^a.                         (10)

The constant also depends on the constants in (1). This bound holds for every 1<=a<=q, not only the order (3).

The underlying derivative bound requested in the task is, for all 0<=k<=a,

    |F_N^(k)(t)|
      <= exp(C_J q) k! (C_alpha/log q)^k.                       (11)

Each individual mode obeys the same bound. The factor N was included in (8), so (10)-(11) already control their full sum.

In fact all bounds in this note also apply to the sum of absolute values of the individually transformed modes in the specified range. To see this, apply (6) or (7) to each mode and sum its maximum-modulus upper bound; (8) and (19) were proved by precisely those sums. Thus no cancellation between different modes is used even inside the displayed absolute-value estimates.

For the order (3), (10) is negligible compared with a! A^a for every fixed A>0. Indeed Stirling's elementary lower bound gives

    log[ exp(Cq)(q/log q)^a/(a! A^a)]
      <= Cq + a log[e q/(A a log q)]
      = -q sqrt(log log q)(1+o(1)).                            (12)

The term Cq is smaller than the negative leading term.

## 3. Every intermediate cutoff N=o(sqrt(a)) is negligible

Estimate (6) gives substantially more than the fixed-alpha result. Let N=N(q)>=1 satisfy N^2/a ->0, and define

    rho=a/(X_max N^2) ->infinity,
    R_q=min{ (1/8)log rho, a/sqrt(K) }.                         (13)

If K is replaced by a fixed positive upper bound C_K q^2/log q, the same definition and estimates apply. By (4), both entries in the minimum tend to infinity, so R_q->infinity. Furthermore

    Y=X_max N^2 exp(4R_q) <= a/sqrt(rho)=o(a),
    KR_q/a <= sqrt(K)=o(a).                                    (14)

Also R_q=o(a), log N=o(a), and log Y=O(log a+R_q)=o(a). Equations (6), (8), and (14) therefore give

    |T_a[F_N](t)|
      <= a! exp[-a log R_q+o(a)].                             (15)

All estimates are uniform for t in J and for coefficients satisfying (1). Equivalently,

    (|T_a[F_N](t)|/a!)^(1/a) ->0.                             (16)

In particular

    T_a[F_N]=o(a! A^a)

for every fixed A>0. This covers the full range of intermediate cutoffs N=o(sqrt(a)), including cutoffs larger than every fixed q^alpha with alpha<1/2.

### A fixed fractional lower cutoff

For a fixed delta>0 and N<=delta sqrt(a), use any fixed R>0 in (6) and (8). Since K/a^2->0,

    limsup_(q->infinity)
      (sup_(t in J)|T_a[F_N](t)|/a!)^(1/a)
        <= exp(X_max delta^2 exp(4R))/R.                       (17)

For any target A>0, first choose a fixed R with 1/R<A, then choose delta small enough that the right side is strictly smaller than A. For example, take R=2/A and require

    X_max delta^2 exp(4R)<log(3/2).

Then the bound in (17) is at most 3A/4. It follows that all modes n<=delta sqrt(a) are exponentially negligible relative to a! A^a. This provides a fixed lower edge for a subsequent saddle band.

## 4. A fixed upper cutoff for the saddle band

The same method also controls high modes. Fix 0<r<pi/8. For t in J and |z-t|<=r,

    Re[pi n^2 exp(4z)]
      >= X_min n^2 exp(-4r) cos(4r)
      = c_r n^2,

where c_r>0. The polynomial prefactors are bounded by C_(r,J)n^4, so

    |Phi_n(z)| <= C_(r,J)n^4 exp(-c_r n^2).                     (18)

This proves uniform absolute convergence of the theta series and all its finite tails on the disk. In particular, for

    F_(>=N)(z)=sum_(n>=N)Phi_n(z),

an elementary Gaussian tail estimate gives

    M_(F_(>=N))(r) <= C_(r,J) exp(-c_r N^2/2).                 (19)

For N>=M sqrt(a), apply (6), use Kr/a=o(a) from (4), and obtain

    |T_a[F_(>=N)](t)|
      <= a! r^(-a) exp[-(c_r/2)M^2 a+o(a)].                   (20)

Given A>0, a sufficiently large fixed M makes

    r^(-1)exp[-(c_r/2)M^2]<A.

The high transformed tail is then exponentially negligible relative to a! A^a.

## Conclusion and the remaining task

Under the coefficient bound (1), the transformed derivative part can be localized, on the a! A^a scale, to a fixed band

    delta sqrt(a) <= n <= M sqrt(a),

with delta>0 small and M finite chosen relative to A and J. Both excluded ranges are bounded in absolute value, so the conclusions do not rely on favorable cancellation. The intermediate range n=o(sqrt(a)) has the stronger vanishing-root bound (16).

What remains is the sign and a quantitative lower bound for the transformed sum within this band, together with the separate integral-tail control. No single-mode saddle lower bound automatically controls the signs or cancellation of the other O(sqrt(a)) modes in that band.
