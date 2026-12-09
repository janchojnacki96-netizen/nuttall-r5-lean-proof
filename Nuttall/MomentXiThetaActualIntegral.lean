import Nuttall.MomentXiThetaBoundary
import Nuttall.MomentXiThetaAuxiliaryBound
import Nuttall.PointWitnessRealTail

namespace Nuttall

open MeasureTheory Set

private theorem xi_phi_superexp (t : ℝ) (ht : 0 ≤ t) :
    W5.Phi t ≤ 32 * Real.exp (t - Real.exp (4*t)) := by
  refine (phi_le_witness_doubleExp ht).trans ?_
  have hpi : (2:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hprod := mul_le_mul_of_nonneg_right hpi (Real.exp_nonneg (4*t))
  have he : Real.exp (t - Real.pi * Real.exp (4*t) / 2) ≤
      Real.exp (t - Real.exp (4*t)) :=
    Real.exp_le_exp.mpr (by linarith only [hprod])
  exact mul_le_mul_of_nonneg_left he (by norm_num)

private theorem xi_actual_superexp (t : ℝ) (ht : 0 ≤ t) :
    ‖momentXiTheta t‖ ≤ 160 * Real.exp (t - Real.exp (4*t)) ∧
    ‖deriv momentXiTheta t‖ ≤ 160 * Real.exp (t - Real.exp (4*t)) ∧
    ‖W5.Phi t‖ ≤ 160 * Real.exp (t - Real.exp (4*t)) := by
  have hJ0 := momentXiTheta_nonneg t
  have hA0 := auxiliaryTheta_nonneg t
  have hJ : momentXiTheta t ≤ auxiliaryTheta t :=
    (momentXiTheta_le_auxiliary_div_pi t ht).trans
      (div_le_self hA0 (by linarith only [Real.pi_gt_three]))
  have hA := (auxiliaryTheta_le_phi t ht).trans (xi_phi_superexp t ht)
  have he := Real.exp_nonneg (t - Real.exp (4*t))
  simp only [Real.norm_eq_abs]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg hJ0]
    linarith only [hJ,hA,he]
  · rw [momentXiTheta_deriv]
    exact abs_le.mpr ⟨by linarith only [hJ0,hA,he],by linarith only [hJ,hA,hA0,he]⟩
  · rw [abs_of_nonneg (W5.Phi_pos t ht).le]
    linarith only [xi_phi_superexp t ht,he]

/-- Weighted theta integration by parts for the actual kernel. The remaining
completed-zeta identification uses a Mellin change of variables, not a
further hypothesis on the three boundary terms. -/
theorem momentXiTheta_actual_integral (w : ℝ) :
    8 * (∫ t in Ioi (0:ℝ), momentXiCosh w t * W5.Phi t) =
      1/2 + (w^2-1) * (∫ t in Ioi (0:ℝ), momentXiCosh w t * momentXiTheta t) :=
  momentXiTheta_integral_of_superexp_bounds w 160 (by norm_num)
    W5.Phi_differentiable.continuous
    (fun t ht => (xi_actual_superexp t ht).1)
    (fun t ht => (xi_actual_superexp t ht).2.1)
    (fun t ht => (xi_actual_superexp t ht).2.2)

#print axioms momentXiTheta_actual_integral

end Nuttall
