import Nuttall.MomentSectorXiFactorLimit
import Nuttall.MomentSectorFactorPolynomial
import Nuttall.SectorPolynomialPrefix
import Nuttall.SectorPolynomialCoefficientLimit

namespace Nuttall

open Filter Set
open scoped BigOperators Topology

private theorem sectorToeplitzPrefix_cast_complex (a : ℕ → ℕ → ℝ) (n j : ℕ) :
    (sectorToeplitzPrefixCoefficients (R := ℝ) a n j : ℂ) =
      sectorToeplitzPrefixCoefficients (fun k l => (a k l:ℂ)) n j := by
  induction n generalizing j with
  | zero =>
    by_cases h : j=0 <;> simp [sectorToeplitzPrefixCoefficients,h]
  | succ n ih =>
    simp only [sectorToeplitzPrefixCoefficients,upperToeplitzConvolution,
      Complex.ofReal_sum,Complex.ofReal_mul,ih]

/-- From the locally uniform analytic factor limit to the coefficient
limit required by the verified finite Toeplitz determinant argument.
The existence and actual zero ordering of this product are not assumed
inside this theorem. -/
theorem thetaMomentDeterminant_pos_of_xi_product_locallyUniformlyOn
    {n r : ℕ} (hr : 1≤r) (F : ℕ → SectorFactor) (hF : ∀ j, (F j).admissible r)
    {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hz : 0 ∈ U)
    (h : TendstoLocallyUniformlyOn
      (fun N => (∏ j ∈ Finset.range N,(F j).complexPolynomial).eval) f atTop U)
    (ha : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      (fun j => ((riemannXiEvenCoefficient j/riemannXiEvenCoefficient 0:ℝ):ℂ))) 0) :
    0 < thetaMomentDeterminant n r := by
  apply thetaMomentDeterminant_pos_of_normalizedXiFactorLimit hr F hF
  intro j
  have H := tendsto_polynomial_coeff_of_locallyUniformlyOn hU hz h ha j
  have H' := Complex.continuous_re.continuousAt.tendsto.comp H
  have hCoeff (N : ℕ) : (∏ k ∈ Finset.range N,(F k).complexPolynomial).coeff j =
      (sectorToeplitzPrefixCoefficients (R := ℝ) (fun k => (F k).coefficients) N j : ℂ) := by
    have hC :
        (fun k : ℕ => fun l : ℕ => (F k).complexPolynomial.coeff l) =
          fun k l => ((F k).coefficients l : ℂ) := by
      funext k l
      exact (F k).complexPolynomial_coeff l
    rw [← sectorToeplitzPrefixCoefficients_eq_polynomial_coeff,
      sectorToeplitzPrefix_cast_complex, hC]
  simpa only [Function.comp_def,hCoeff,Complex.ofReal_re] using H'

#print axioms thetaMomentDeterminant_pos_of_xi_product_locallyUniformlyOn

end Nuttall
