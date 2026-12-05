import Nuttall.PointWitnessFourierAnalyticError
import Nuttall.PointWitnessComplexSpatialError
import Nuttall.WitnessFourierTightBudget

namespace Nuttall

open MeasureTheory Set

/-- Compose the two analytic errors with a separate rounding certificate.
The input to the rounding certificate is the exact mesh quadrature,
and the output is a proposed real archived center. -/
theorem abs_positiveMoment_sub_center_le_paperRadius
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L T A b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 1 ≤ L) (hL' : L ≤ 256)
    (htL : L*t ≤ 1) (hT : 6 ≤ T) (hT' : T ≤ 12) (hcut : 3 ≤ T/2-t)
    (s : ℕ) {N : ℕ} (hN : 0 < N) (he : 2 ∣ N) (hNM : N ≤ 131072)
    (hA : L*(13/4) ≤ A) (P : ℤ)
    (hround : |(witnessMomentExactQuadrature t L T s N).re-b| ≤
      Real.exp A * (2:ℝ)^P) :
    |(∫ x in Ioi (0:ℝ), witnessComplexMoment t L s (x:ℂ)).re-b| ≤
      paperPositiveWitnessRadius A (Real.pi*(N:ℝ)/(4*T)) P := by
  let I := ∫ x in Ioi (0:ℝ), witnessComplexMoment t L s (x:ℂ)
  let J := ∫ x in (0:ℝ)..T/2, witnessMomentPeriodization t L T s x
  let Q := witnessMomentExactQuadrature t L T s N
  have hTp : 0 < T := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hg := (continuous_periodizedWitnessMoment hpar ht ht' hL₀ hL' hTp s).intervalIntegrable
    (μ:=volume) 0 (T/2)
  have hSpatial : |I.re-J.re| ≤ (10:ℝ)^9*Real.exp (L*(13/4))*Real.exp (-60000) := by
    rw [← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    have H := norm_witnessComplexMoment_halfline_sub_periodized_le hpar ht ht' hL hL'
      htL hT hT' hcut s hg
    simpa only [I,J,witnessMomentPeriodization,show L*13/4=L*(13/4) by ring] using H
  have hAlias : |J.re-Q.re| ≤
      (10:ℝ)^9*Real.exp (L*(13/4))*Real.exp (-Real.pi*(N:ℝ)/(4*T)) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans
      (norm_witnessMomentPeriodization_quadrature_le hpar ht ht' hL₀ hL' htL hTp hT' s hN he hNM)
  have hGrowth := Real.exp_le_exp.mpr hA
  have hS : |I.re-J.re| ≤ Real.exp A*((10:ℝ)^9*Real.exp (-60000)) := by
    calc
      _ ≤ (10:ℝ)^9*Real.exp (L*(13/4))*Real.exp (-60000) := hSpatial
      _ = Real.exp (L*(13/4))*((10:ℝ)^9*Real.exp (-60000)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hGrowth (by positivity)
  have hQ : |J.re-Q.re| ≤ Real.exp A*((10:ℝ)^9*Real.exp (-Real.pi*(N:ℝ)/(4*T))) := by
    calc
      _ ≤ (10:ℝ)^9*Real.exp (L*(13/4))*Real.exp (-Real.pi*(N:ℝ)/(4*T)) := hAlias
      _ = Real.exp (L*(13/4))*((10:ℝ)^9*Real.exp (-Real.pi*(N:ℝ)/(4*T))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hGrowth (by positivity)
  change |I.re-b| ≤ _
  calc
    _ = |(I.re-J.re)+(J.re-Q.re)+(Q.re-b)| := by congr 1; ring
    _ ≤ |I.re-J.re|+|J.re-Q.re|+|Q.re-b| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (Real.exp A*((10:ℝ)^9*Real.exp (-60000)) +
        Real.exp A*((10:ℝ)^9*Real.exp (-Real.pi*(N:ℝ)/(4*T)))) +
        Real.exp A*(2:ℝ)^P := add_le_add (add_le_add hS hQ) hround
    _ = _ := by
      unfold paperPositiveWitnessRadius
      rw [show -(Real.pi*(N:ℝ)/(4*T)) = -Real.pi*(N:ℝ)/(4*T) by ring]
      ring

#print axioms abs_positiveMoment_sub_center_le_paperRadius

end Nuttall
