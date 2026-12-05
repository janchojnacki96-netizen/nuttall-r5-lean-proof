import Nuttall.MomentXiComplexSeries
import Nuttall.MomentXiPhiCoshSeries

namespace Nuttall

open Complex MeasureTheory Set

/-- The nonnegative moment coefficients majorize the complex
squared-variable series by the real cosh transform at radius sqrt ‖z‖. -/
theorem norm_xiIntegralSquaredSeries_le_cosh (z : ℂ) :
    ‖xiIntegralSquaredSeries.sum z‖ ≤
      8*(∫ t in Ioi (0:ℝ), momentXiCosh (2*Real.sqrt ‖z‖) t * W5.Phi t) := by
  let w := Real.sqrt ‖z‖
  have hw : w^2=‖z‖ := Real.sq_sqrt (norm_nonneg _)
  have he (j : ℕ) :
      ‖(xiIntegralEvenCoeff j:ℂ)*z^j‖ = xiIntegralEvenCoeff j*w^(2*j) := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (xiIntegralEvenCoeff_nonneg j),
      pow_mul,hw]
  have H := hasSum_momentXiPhi_cosh w
  have hS : HasSum (fun j : ℕ => ‖(xiIntegralEvenCoeff j:ℂ)*z^j‖)
      (8*(∫ t in Ioi (0:ℝ), momentXiCosh (2*w) t * W5.Phi t)) := by
    rw [show (fun j : ℕ => ‖(xiIntegralEvenCoeff j:ℂ)*z^j‖) =
      (fun j : ℕ => xiIntegralEvenCoeff j*w^(2*j)) from funext he]
    exact H
  change ‖FormalMultilinearSeries.ofScalarsSum (fun j => (xiIntegralEvenCoeff j:ℂ)) z‖ ≤ _
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [smul_eq_mul]
  exact (norm_tsum_le_tsum_norm hS.summable).trans_eq hS.tsum_eq

#print axioms norm_xiIntegralSquaredSeries_le_cosh

end Nuttall
