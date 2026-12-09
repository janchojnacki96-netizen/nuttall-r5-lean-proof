import Nuttall.MomentSchurPhaseTailConstants

namespace Nuttall

/-- Smooth part of the zero-counting estimate at the manuscript's
chosen endpoint U. -/
noncomputable def phaseSmoothCount : ℝ :=
  phaseU/(2*Real.pi)*(Real.log (phaseU/(2*Real.pi))-1)+7/8

theorem phase_count_endpoint :
    (110000000000:ℝ) < phaseSmoothCount-50 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have H : phaseU/(2*(3.14159265358979323847:ℝ)) ≤ phaseU/(2*Real.pi) :=
    div_le_div_of_nonneg_left (by norm_num [phaseU]) (by positivity)
      (by linarith only [Real.pi_lt_d20])
  have J : (22.3635:ℝ)-1 ≤ Real.log (phaseU/(2*Real.pi))-1 :=
    sub_le_sub_right phase_log_U_div_two_pi_bounds.1.le _
  have hU : 0 ≤ phaseU := by norm_num [phaseU]
  have K := mul_le_mul H J (by norm_num : (0:ℝ) ≤ 22.3635-1)
    (div_nonneg hU (by positivity : (0:ℝ) ≤ 2*Real.pi))
  unfold phaseSmoothCount
  calc
    _ < phaseU/(2*(3.14159265358979323847:ℝ))*(22.3635-1)+7/8-50 := by norm_num [phaseU]
    _ ≤ _ := by linarith only [K]

theorem phase_count_error_bound : 2*Real.log phaseU < 50 := by
  change 2*Real.log (32400000000:ℝ) < 50
  linarith only [phase_log_U_lt_25]

noncomputable def phaseMomentUpper : ℝ :=
  phaseU^3/(6*Real.pi)*(Real.log (phaseU/(2*Real.pi))-1/3)+100*phaseU^2+1000

theorem phase_moment_upper_bound : phaseMomentUpper < 39752*10^27 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have H : phaseU^3/(6*Real.pi) ≤ phaseU^3/(6*(3.14159265358979323846:ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num [phaseU]) (by norm_num)
      (by linarith only [Real.pi_gt_d20])
  have J : Real.log (phaseU/(2*Real.pi))-1/3 ≤ (22.3636:ℝ)-1/3 :=
    sub_le_sub_right phase_log_U_div_two_pi_bounds.2.le _
  have hlog : (22.3635:ℝ) < Real.log (phaseU/(2*Real.pi)) :=
    phase_log_U_div_two_pi_bounds.1
  have K := mul_le_mul H J
    (by linarith only [hlog] : 0 ≤ Real.log (phaseU/(2*Real.pi))-1/3)
    (by norm_num [phaseU])
  unfold phaseMomentUpper
  refine (add_le_add (add_le_add K le_rfl) le_rfl).trans_lt ?_
  norm_num [phaseU]

/-- The arithmetic loss bound, once the counting estimates give the
three scalar majorants specified in the preprint. The assumptions
are bounds on the actual moment and weighted zero tails, not claims
that those analytic estimates have already been formalized. -/
theorem phase_loss_lt_0931 {A W4 W6 : ℝ} (hA₀ : 0 ≤ A) (h4₀ : 0 ≤ W4) (h6₀ : 0 ≤ W6)
    (hA : A ≤ phaseMomentUpper)
    (h4 : W4 ≤ phaseWeightedScaled 4 / phaseT^4)
    (h6 : W6 ≤ phaseWeightedScaled 6 / phaseT^6) :
    (A^2*W6+(3/2:ℝ)*A*W4)/(3*(1-(phaseU/phaseT)^2)^2) < 0.931 := by
  have H := hA.trans phase_moment_upper_bound.le
  have H4 := h4.trans phase_weighted_four_bound.le
  have H6 := h6.trans phase_weighted_six_bound.le
  have J6 : A^2*W6 ≤ (39752*10^27:ℝ)^2*((1.76582:ℝ)/10^63) :=
    mul_le_mul (pow_le_pow_left₀ hA₀ H 2) H6 h6₀ (by norm_num)
  have J4 : (3/2:ℝ)*A*W4 ≤ (3/2:ℝ)*(39752*10^27)*((2.64660:ℝ)/10^38) :=
    mul_le_mul (mul_le_mul_of_nonneg_left H (by norm_num)) H4 h4₀ (by norm_num)
  refine (div_le_div_of_nonneg_right (add_le_add J6 J4)
    (mul_nonneg (by norm_num) (sq_nonneg _))).trans_lt ?_
  norm_num [phaseU,phaseT]

#print axioms phase_count_endpoint
#print axioms phase_loss_lt_0931

end Nuttall
