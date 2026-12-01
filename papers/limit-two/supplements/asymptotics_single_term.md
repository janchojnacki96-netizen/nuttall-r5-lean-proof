# Single-theta-term obstruction to a naive asymptotic proof

This is an independently derived intermediate note, not a result for the full theta kernel. The theorem below was strengthened after the first draft: no fixed delta is needed.

Let Phi1(t)=exp(t) X(2X-3) exp(-X), X=pi exp(4t), and define P1_{r,m} with the signed derivative-Hankel convention. Then

    P1_{r,m}(t)>0

for every integer m>=64, every 1<=r<=m-1, and all t>=0. In particular, the single-term model satisfies m_1(r)<=r+1 for r>=63 (under the same Wronskian-based sufficiency criterion used for the full kernel).

## Proof

Put L=m-r>=1 and N=r(r-1)/2. The exact positive prefactor is

    C_{r,m}(t)=4^N exp(rt) X^(r+N)/(2^r r! prod_{j=0}^{r-1} Gamma(L+j)).

The determinant equals C times the integral over (0,infinity)^r of

    W_X(u) G_m(u),
    W_X(u)=prod u_i^(L-1) exp(5u_i-X exp(4u_i)) Delta(u) Delta(exp(4u)),
    G_m(u)=sum_{s=0}^r (-1)^s e_s(u) Gamma(m-s)/Gamma(m)
          = E[prod(1-u_i/Y)], Y~Gamma(m,1).

The product of Vandermondes is nonnegative. To verify the entire formula independently, set g(t)=exp(t)X exp(-X). Direct differentiation gives Phi1=-(D+1)g/2. Thus I^k Phi1=(I^(k-1)g-I^k g)/2 for k>=1, and for k>=2 this is the integral of [u^(k-2)/(k-2)!-u^(k-1)/(k-1)!]g(t+u)/2. Reverse columns in the original derivative Hankel matrix, then represent its jth column by I^(L+1+j)Phi1. The derivative polynomials of g have degree i and leading coefficient (-4)^i in X exp(4u). Andreief gives the factor 4^N after the signed determinant convention. Expanding det[u_i^j(1-u_i/(L+j))] gives Delta(u) times the elementary-symmetric sum displayed above. Its denominator for term s is (m-1)...(m-s), which equals Gamma(m)/Gamma(m-s). This proves the gamma formula.

Choose B=log m. If every u_i<=B, the product inside G is nonnegative for Y>=B. On Y>=m/2 its value is at least (1-2B/m)^r. On Y<B its absolute value is at most (2B/Y)^r. Consequently

    G_m(u) >= (1-2B/m)^r Pr(Y>=m/2)
               - 2^r B^m/((m-r) Gamma(m)).

For m>=8, Chebyshev gives Pr(Y>=m/2)>=1/2. For all sufficiently large m, log(1-2B/m)>=-4B/m, so the first term is at least (1/2)m^(-4), since r<m. The negative term is bounded, uniformly r<m, by

    2^m (log m)^m/Gamma(m)
      = exp[-m log m+m log log m+O(m)].

An explicit check gives R <= (1/4)m^(-4) for all m>=64. Indeed Gamma(m)>=( (m-1)/e )^(m-1). The logarithm of this upper bound on R times 4m^4 is

    F(m)=m log(2log m)+(m-1)(1-log(m-1))+4log m+log4.

At m=64, use log10<2.31, log63>4, log64<5, and log4<2 to get F(64)<-19. Its derivative is

    F'(m)=log(2log m/(m-1))+1/log m+4/m<0, m>=64,

because the ratio in the logarithm decreases and is below 1/6 at 64; the last two terms sum to less than 5/16. Thus G_m(u)>=(1/4)m^(-4)>0 throughout [0,log m]^r, uniformly 1<=r<=m-1.

It remains to show that the outside signed contribution cannot overturn a positive inside piece. Everywhere,

    |G_m(u)| <= prod(1+u_i/L).

Indeed Gamma(m-s)/Gamma(m) <= L^(-s). Also

    |Delta(u) Delta(exp(4u))|
      <= prod(1+u_i)^(r-1) exp(4(r-1)u_i).

Since L>=1, the absolute integrand is bounded by

    prod (1+u_i)^(m-1) exp[(4r+1)u_i-X exp(4u_i)]
      <= prod exp[5m u_i-X exp(4u_i)].

Define H=integral_0^infty exp[5m u-(pi/2)exp(4u)]du. Substitute v=exp(4u) to obtain H<=Gamma(5m/4)/(4(pi/2)^(5m/4))<=(2m)^(2m). The last inequality follows from Gamma(5m/4)<=1+Gamma(2m)<=2(2m)^(2m). On the event max u_i>B, retain half of the negative exponential for one such coordinate, yielding the bound

    outside absolute integral
      <= r exp[-X m^4/2] H^r
      <= r exp[2rm log(2m)-X m^4/2].

For a positive inside lower bound, take all coordinates in J=[1/20,1/10], separated into ordered intervals of length |J|/(2r). On J, the same gamma estimate with B=1/10 gives G>=g0=(1/4)exp(-0.4) for m>=8, uniformly r<m. The exact lower bound on the positive core is

    g0 20^[-r(m-1)] 2^(-r) r^(-r^2)
       (prod_{k=1}^{r-1} k!)^2 exp[-Xr exp(0.4)].

To see this, each spacing is at least (j-i)/(40r), and each exponential spacing is at least four times the original spacing. For an elementary bound on the factorial product, use

    sum_{k=1}^{r-1}(r-k)log(k/r)
      >= r sum_{k=1}^{r-1}log(k/r) >= -r^2.

This gives, with generous constants,

    inside positive integral >= exp[-8rm-X r exp(0.4)].

The outside/inside ratio is at most

    r exp[(8+2log(2m))rm-X(m^4/2-r exp(0.4))].

For m>=64, r<m, X>=pi, log(2m)<=m/4, exp(0.4)<3/2, and pi>3 show that the logarithm of this ratio is less than -m^4/2. Indeed the positive terms are at most 9m^2+m^3/2, while X(m^4/2-r exp(0.4))>=m^4. Thus the entire outside absolute mass is strictly smaller than the positive inside mass. Positivity follows with the stated explicit threshold.

## Consequence for Toda

For any fixed 0<epsilon<1 and m=floor((2-epsilon)r), the same result applies to ranks r,r-1,r-2 (uniformly, after slightly shrinking delta). Therefore

    (log P1_{r-1,m})'' = -P1_{r,m} P1_{r-2,m}/(P1_{r-1,m})^2 < 0.

Every admissible centered ratio for the single-term model is strictly below 1. Thus a leading approximation by that model cannot by itself prove the proposed >1 ratio for the full theta kernel. To transfer its curvature one would need a quantitative curvature error, and if that error were negligible relative to the model's negative curvature the desired sign would actually be impossible at that scale. Full theta corrections must be controlled at the determinant/curvature level.

## Exact m=0 calculation

For comparison, when m=0,

    P1_{r,0}=4^(r(r-1)) prod_{j=0}^{r-1}j! exp[r(t-X)]
             X^(r(r+1)/2) Q_r(X),
    Q_r(X)=E[(2X-Z)^r], Z~chi-square(3).

The polynomial identities Q'_r=2r Q_{r-1} and

    Q_{r+1}=(2X-2r-3)Q_r+4rX Q_{r-1}

give a direct verification via Toda and the r=0,1 seeds. Even Q_r are positive; odd Q_r are strictly increasing with one positive root. A Laplace comparison of the positive endpoint and negative saddle gives the leading root X_r/r -> alpha, alpha exp(alpha)=exp(-1), alpha approximately 0.2784645428. This does not address m comparable to 2r; it only gives an exact worked model and an analytically chosen scale in the unintegrated case.
