import Nuttall.WeightedThetaDerivativeDirect

namespace Nuttall

/-- This is the decaying half of the weighted theta kernel before the
two integrations by parts in the completed-zeta transform. -/
noncomputable def momentXiTheta (t : ℝ) : ℝ :=
  (weightedTheta t-Real.exp t)/2

theorem momentXiTheta_hasDerivAt (t : ℝ) :
    HasDerivAt momentXiTheta (momentXiTheta t-4*auxiliaryTheta t) t := by
  have H := ((weightedTheta_hasDerivAt_direct t).sub (Real.hasDerivAt_exp t)).div_const (2:ℝ)
  convert H using 1
  · rfl
  · unfold momentXiTheta
    ring

theorem momentXiTheta_deriv (t : ℝ) :
    deriv momentXiTheta t = momentXiTheta t-4*auxiliaryTheta t :=
  (momentXiTheta_hasDerivAt t).deriv

theorem momentXiTheta_deriv_hasDerivAt (t : ℝ) :
    HasDerivAt (deriv momentXiTheta) (momentXiTheta t+8*W5.Phi t) t := by
  rw [show deriv momentXiTheta = (fun u => momentXiTheta u-4*auxiliaryTheta u)
    from funext momentXiTheta_deriv]
  have H := (momentXiTheta_hasDerivAt t).sub ((auxiliaryTheta_hasDerivAt t).const_mul 4)
  convert H using 1 <;> ring

/-- The factor 8 at the differential step of the xi normalization. -/
theorem momentXiTheta_second_deriv_sub (t : ℝ) :
    deriv (deriv momentXiTheta) t - momentXiTheta t = 8*W5.Phi t := by
  rw [(momentXiTheta_deriv_hasDerivAt t).deriv]
  ring

private theorem weightedTheta_deriv_zero : deriv weightedTheta 0 = 0 := by
  let v := weightedTheta 0-8*auxiliaryTheta 0
  have H : HasDerivAt weightedTheta v 0 := weightedTheta_hasDerivAt_direct 0
  have Hneg : HasDerivAt weightedTheta (-v) 0 := by
    have H_at : HasDerivAt weightedTheta v (-(0:ℝ)) := by simpa using H
    have Hc := H_at.comp 0 (hasDerivAt_neg' (x := (0:ℝ)))
    have E : (fun t : ℝ => weightedTheta (-t)) = weightedTheta :=
      funext weightedTheta_even
    change HasDerivAt (fun t : ℝ => weightedTheta (-t)) (v*(-1)) 0 at Hc
    rwa [E,mul_neg_one] at Hc
  have Hv : v = -v := H.deriv.symm.trans Hneg.deriv
  rw [H.deriv]
  linarith

/-- This boundary value contributes the additive 1/2 in xi. -/
theorem momentXiTheta_deriv_zero : deriv momentXiTheta 0 = -(1/2:ℝ) := by
  have H := (((weightedTheta_hasDerivAt_direct 0).sub
    (Real.hasDerivAt_exp 0)).div_const (2:ℝ)).deriv
  change deriv momentXiTheta 0 = _ at H
  rw [H,← (weightedTheta_hasDerivAt_direct 0).deriv,weightedTheta_deriv_zero,Real.exp_zero]
  norm_num

#print axioms momentXiTheta_second_deriv_sub
#print axioms momentXiTheta_deriv_zero

end Nuttall
