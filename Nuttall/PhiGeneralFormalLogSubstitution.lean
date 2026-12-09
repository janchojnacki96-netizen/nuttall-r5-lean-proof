import Nuttall.PhiGeneralFormalODE
import Nuttall.PhiGeneralLogGauge

namespace Nuttall

open scoped PowerSeries
open PowerSeries

/-- Substitution by the logarithmic step makes the exponential
coordinate exactly affine in the new formal variable. -/
theorem phiFormalCoordinate_subst_logStep (x : ℝ) :
    (phiFormalCoordinate x).subst phiGeneralLogStep =
      PowerSeries.C x * (1+(PowerSeries.X:ℝ⟦X⟧)) := by
  have h := PowerSeries.HasSubst.of_constantCoeff_zero' phiGeneralLogStep_constantCoeff
  have h₄ : PowerSeries.HasSubst (PowerSeries.C (4:ℝ)*(PowerSeries.X:ℝ⟦X⟧)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [phiFormalCoordinate,PowerSeries.subst_mul h,PowerSeries.subst_C,phiFormalExp,
    PowerSeries.subst_comp_subst_apply h₄ h,PowerSeries.subst_mul h,PowerSeries.subst_C,
    PowerSeries.subst_X h]
  change PowerSeries.C x * (PowerSeries.exp ℝ).subst (PowerSeries.C (4:ℝ)*phiGeneralLogStep) = _
  rw [phiGeneralLogStep_exp_inverse]

#print axioms phiFormalCoordinate_subst_logStep

end Nuttall
