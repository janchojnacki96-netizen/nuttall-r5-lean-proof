import Nuttall.SraDensityMomentIntegrability
import Nuttall.LaplaceDensityAnalyticReciprocal
import Nuttall.ReciprocalToeplitzMinor
import Nuttall.ToeplitzCoefficientScaling

namespace Nuttall

open MeasureTheory Set

/-- An analytic reciprocal represented by a one-sided density gives strict
signs for the corresponding shifted coefficient minor in the range n≤r,
provided the actual density satisfies the stated strict total-positivity
condition. No moment integrability, convergence at the boundary, or Schur
identity is included as an extra hypothesis. -/
theorem shiftedCoeffDet_pos_of_analyticDensity
    {n r : ℕ} (hn : 0<n) (hnr : n≤r)
    (a : ℤ → ℝ) (hneg : ∀ j<0,a j=0)
    {c d : ℝ} (hc : 0<c) (hd : 0<d) (h0 : c*a 0=1)
    {F f : ℝ → ℝ} (hF : AnalyticAt ℝ F 0) (hF₀ : F 0 ≠ 0)
    (hf : Measurable f) (hnn : ∀ t,0≤f t) (hzero : ∀ t≤0,f t=0)
    (hi : IntegrableOn f (Ioi (0:ℝ)) volume) {ε : ℝ} (hε : 0<ε)
    (hL : ∀ s ∈ Ioo (0:ℝ) ε, weightedLaplaceDensity f 0 s=(F s)⁻¹)
    (hCoeff : ∀ k, normalizedDerivZero F k=c*d^k*a (k:ℤ))
    (hTP : ∀ x z : Fin n → ℝ,
      StrictMono x → StrictMono z → (∀ i, z i < x i) →
      0 < (Matrix.of (fun i j => f (x i-z j))).det) :
    0 < (Matrix.of (fun i j : Fin r => a ((n:ℤ)+j.val-i.val))).det := by
  obtain ⟨hM,hconvolution⟩ := analytic_reciprocal_density_moments hF hF₀ hf hnn hi hε hL
  have H := shiftedToeplitz_pos_of_density_moments hnr hf hzero hM hTP
  have hCoeffF : normalizedDerivZero F = (fun k : ℕ => c*d^k*a (k:ℤ)) := funext hCoeff
  have H0 : normalizedDerivZero F 0 = 1 := by rw [hCoeffF]; simpa using h0
  have he := reciprocalToeplitzMinor_eq hn hnr (normalizedDerivZero F) (reciprocalMoments f)
    H0 (by simpa only [reciprocalMoments] using hconvolution)
  rw [hCoeffF,shiftedToeplitzBlock_scaled_coefficients a hneg c d hd n r] at he
  rw [← he] at H
  exact (mul_pos_iff_of_pos_left (by positivity)).mp H

#print axioms shiftedCoeffDet_pos_of_analyticDensity

end Nuttall
