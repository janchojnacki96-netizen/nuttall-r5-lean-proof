import Nuttall.MomentXiNormalizedSeries
import Nuttall.MomentDeterminantBoundary
import Mathlib.Analysis.Complex.Norm

namespace Nuttall

open Complex
open scoped BigOperators

private theorem xi_coeff_pos (n : ℕ) : 0<riemannXiEvenCoefficient n := by
  unfold riemannXiEvenCoefficient
  exact mul_pos (by positivity) (thetaEvenMoment_pos _ (Int.natCast_nonneg n))

/-- Each positive even coefficient alone is a lower bound for
normalized xi on the nonnegative real ray in the squared variable. -/
theorem xiNormalizedSquare_norm_ge_single_on_squares (n : ℕ) (u : ℝ) :
    (riemannXiEvenCoefficient n/riemannXiEvenCoefficient 0)*u^(2*n) ≤
      ‖xiNormalizedSquare ((u:ℂ)^2)‖ := by
  let c : ℂ := ((riemannXiEvenCoefficient 0:ℝ):ℂ)⁻¹
  let d (j : ℕ) : ℝ := riemannXiEvenCoefficient j/riemannXiEvenCoefficient 0
  have H := (hasSum_riemannXiRegularized_complex_even_moments (u:ℂ)).mul_left c
  rw [← xiIntegralSquaredSeries_eq_centered] at H
  have he (j : ℕ) : c*((xiIntegralEvenCoeff j:ℂ)*(u:ℂ)^(2*j)) =
      ((d j*u^(2*j):ℝ):ℂ) := by
    rw [xiIntegralEvenCoeff_eq_riemannXiEvenCoefficient]
    simp only [c,d,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv]
    ac_rfl
  rw [show (fun j : ℕ => c*((xiIntegralEvenCoeff j:ℂ)*(u:ℂ)^(2*j))) =
    (fun j : ℕ => ((d j*u^(2*j):ℝ):ℂ)) from funext he] at H
  change HasSum (fun j : ℕ => ((d j*u^(2*j):ℝ):ℂ))
    (xiNormalizedSquare ((u:ℂ)^2)) at H
  have hcSum := H.tsum_eq
  rw [← Complex.ofReal_tsum] at hcSum
  have hRe := congrArg Complex.re hcSum
  change ((↑(∑' j : ℕ, d j*u^(2*j)) : ℂ)).re = _ at hRe
  rw [Complex.ofReal_re] at hRe
  have H' := (Complex.summable_ofReal.mp H.summable).hasSum
  rw [hRe] at H'
  have hnon (j : ℕ) : 0≤d j*u^(2*j) := by
    rw [pow_mul]
    exact mul_nonneg (div_nonneg (xi_coeff_pos j).le (xi_coeff_pos 0).le)
      (pow_nonneg (sq_nonneg u) _)
  have HN := H'.summable.sum_le_tsum ({n} : Finset ℕ) (fun j _ => hnon j)
  rw [Finset.sum_singleton,H'.tsum_eq] at HN
  exact HN.trans (Complex.re_le_norm _)

/-- No finite linear product can equal normalized xi. After a
canonical product identity this also proves infinitude of its tagged
zeros, rather than assuming it when enumerating them. -/
theorem xiNormalizedSquare_ne_finset_linear_product {ι : Type*}
    (S : Finset ι) (c : ι → ℂ) :
    xiNormalizedSquare ≠ fun z : ℂ => ∏ i ∈ S,(1+c i*z) := by
  intro H
  let n := S.card
  let d := riemannXiEvenCoefficient (n+1)/riemannXiEvenCoefficient 0
  let M := ∏ i ∈ S,(1+‖c i‖)
  have hd : 0<d := div_pos (xi_coeff_pos _) (xi_coeff_pos _)
  have hM : 0≤M := Finset.prod_nonneg (fun _ _ => by positivity)
  let u := M/d+1
  have hU : 1≤u := by dsimp [u]; linarith [div_nonneg hM hd.le]
  have hu : 0<u := zero_lt_one.trans_le hU
  have hGrow := xiNormalizedSquare_norm_ge_single_on_squares (n+1) u
  change d*u^(2*(n+1))≤_ at hGrow
  rw [H,Complex.norm_prod] at hGrow
  have hP : (∏ i ∈ S,‖1+c i*(u:ℂ)^2‖)≤M*u^(2*n) := by
    calc
      _ ≤ ∏ i ∈ S,((1+‖c i‖)*u^2) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
        intro i hi
        have hI : ‖1+c i*(u:ℂ)^2‖≤1+‖c i‖*u^2 := by
          have h := norm_add_le (1:ℂ) (c i*(u:ℂ)^2)
          rwa [norm_one,Complex.norm_mul,Complex.norm_pow,Complex.norm_real,Real.norm_of_nonneg hu.le] at h
        have hU₂ : 1≤u^2 := one_le_pow₀ hU
        nlinarith only [hI,hU₂]
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,← pow_mul]
  have H' := hGrow.trans hP
  rw [show 2*(n+1)=2*n+2 by omega,pow_add] at H'
  have H'' : d*u^2≤M := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hu (2*n))).mp
    nlinarith only [H']
  have huM : d*u=M+d := by
    dsimp [u]
    field_simp [hd.ne']
  nlinarith only [H'',huM,mul_nonneg (show 0≤u-1 by linarith only [hU]) (mul_nonneg hd.le hu.le),hd]

#print axioms xiNormalizedSquare_ne_finset_linear_product

end Nuttall
