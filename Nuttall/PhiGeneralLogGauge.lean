import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nuttall

open PowerSeries
open scoped PowerSeries

/-- The unscaled local coordinate inverse is log(1+u)/4. -/
noncomputable def phiGeneralLogStep : ℝ⟦X⟧ :=
  PowerSeries.C (1/4:ℝ) * PowerSeries.log ℝ

/-- The same gauge used by the finite rank-eight rows, now as a
formal power series at every degree. -/
noncomputable def phiGeneralGauge (a : ℝ) : ℝ⟦X⟧ :=
  (PowerSeries.exp ℝ).subst
    (PowerSeries.C a * PowerSeries.X - PowerSeries.C (5/4:ℝ) * PowerSeries.log ℝ)

theorem phiGeneralLogStep_constantCoeff : phiGeneralLogStep.constantCoeff = 0 := by
  simp [phiGeneralLogStep]

theorem phiGeneralLogStep_coeff_one : PowerSeries.coeff 1 phiGeneralLogStep = 1/4 := by
  rw [phiGeneralLogStep,PowerSeries.coeff_C_mul,PowerSeries.coeff_one_log,mul_one]

theorem phiGeneralGauge_constantCoeff (a : ℝ) : (phiGeneralGauge a).constantCoeff = 1 := by
  let F : ℝ⟦X⟧ := PowerSeries.C a * PowerSeries.X -
    PowerSeries.C (5/4:ℝ) * PowerSeries.log ℝ
  have hzero : F.constantCoeff = 0 := by
    dsimp only [F]
    rw [map_sub,map_mul,map_mul,PowerSeries.constantCoeff_X,PowerSeries.constantCoeff_log,
      mul_zero,mul_zero,sub_zero]
  change PowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst F) = 1
  calc
    _ = MvPowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst F) :=
      PowerSeries.constantCoeff_eq _
    _ = algebraMap ℝ ℝ (PowerSeries.constantCoeff (PowerSeries.exp ℝ)) :=
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hzero _
    _ = 1 := by rw [PowerSeries.constantCoeff_exp, map_one]

/-- The formal substitution is inverse to the exponential change
of variable used to remove the leading theta term. -/
theorem phiGeneralLogStep_exp_inverse :
    (PowerSeries.exp ℝ).subst (PowerSeries.C (4:ℝ)*phiGeneralLogStep) =
      1 + (PowerSeries.X:ℝ⟦X⟧) := by
  have H : PowerSeries.C (4:ℝ)*phiGeneralLogStep = PowerSeries.log ℝ := by
    unfold phiGeneralLogStep
    rw [← mul_assoc,← map_mul]
    norm_num
  rw [H,PowerSeries.subst_exp_log]

#print axioms phiGeneralLogStep_exp_inverse

end Nuttall
