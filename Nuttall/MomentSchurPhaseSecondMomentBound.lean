import Nuttall.MomentSchurPhaseSmoothCounting
import Nuttall.MomentSchurPhaseLossConstants
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

namespace Nuttall

open MeasureTheory Set
open scoped BigOperators

noncomputable def phaseSmoothCountingCurve (x : ℝ) : ℝ :=
  x/(2*Real.pi)*(Real.log (x/(2*Real.pi))-1)+7/8

private noncomputable def phaseSmoothCountPrimitive (x : ℝ) : ℝ :=
  x^3/(3*Real.pi)*(Real.log (x/(2*Real.pi))-4/3)+(7/8-50)*x^2

private theorem phaseSmoothCountPrimitive_hasDerivAt {x : ℝ} (hx : 0<x) :
    HasDerivAt phaseSmoothCountPrimitive (2*x*(phaseSmoothCountingCurve x-50)) x := by
  have hp := Real.pi_ne_zero
  have hlog := (Real.hasDerivAt_log (div_ne_zero hx.ne' (by positivity : 2*Real.pi ≠ 0))).comp x
    ((hasDerivAt_id x).div_const (2*Real.pi))
  have hlog' : HasDerivAt (fun t : ℝ => Real.log (t/(2*Real.pi))) x⁻¹ x := by
    convert hlog using 1
    · rfl
    · rw [inv_div]
      field_simp [hx.ne',hp]
  have hleft := ((((hasDerivAt_id x).pow 3).div_const (3*Real.pi)).mul
    (hlog'.sub_const (4/3:ℝ)))
  have hright := (((hasDerivAt_id x).pow 2).const_mul (7/8-50:ℝ))
  convert hleft.add hright using 1
  · rfl
  · unfold phaseSmoothCountingCurve
    dsimp
    field_simp [hx.ne',hp]
    ring

private theorem phaseSmoothCountPrimitive_fourteen_nonpos :
    phaseSmoothCountPrimitive 14≤0 := by
  have hp := Real.pi_pos
  have harg : 0 < (14:ℝ)/(2*Real.pi) := by positivity
  have H := Real.log_le_sub_one_of_pos harg
  have Hr : (14:ℝ)/(2*Real.pi) ≤ 14/(2*3) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
  have Hlog : Real.log ((14:ℝ)/(2*Real.pi))-4/3≤0 := by linarith
  unfold phaseSmoothCountPrimitive
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) Hlog) (by norm_num)

/-- A finite collection containing the zeros through the manuscript
height has the stated second-moment bound from the counting estimate.
The endpoint and the pointwise lower count are separate premises. -/
theorem phaseFiniteMoment_le_manuscriptUpper {ι : Type*}
    (P : Finset ι) (γ : ι → ℝ)
    (hγ : ∀ i∈P, 0≤γ i ∧ γ i≤phaseU)
    (hCard : (P.card:ℝ) ≤ phaseSmoothCount+50)
    (hCount : ∀ t∈Icc (14:ℝ) phaseU, phaseSmoothCountingCurve t-50 ≤ phaseFiniteCountLT P γ t) :
    (∑ i∈P, (γ i)^2) ≤ phaseMomentUpper := by
  have hU : (14:ℝ)≤phaseU := by norm_num [phaseU]
  have hlog : ContinuousOn (fun x : ℝ => Real.log (x/(2*Real.pi))) (uIcc (14:ℝ) phaseU) := by
    apply (continuous_id.div_const (2*Real.pi)).continuousOn.log
    intro x hx
    rw [uIcc_of_le hU] at hx
    exact div_ne_zero (show 0<x by linarith [hx.1]).ne' (by positivity)
  have hc : ContinuousOn (fun x : ℝ => 2*x*(phaseSmoothCountingCurve x-50))
      (uIcc (14:ℝ) phaseU) := by
    unfold phaseSmoothCountingCurve
    fun_prop (disch := assumption)
  have hi : IntervalIntegrable (fun x : ℝ => 2*x*(phaseSmoothCountingCurve x-50)) volume 14 phaseU :=
    hc.intervalIntegrable
  have H := phaseFiniteMoment_le_of_count_bounds P γ (show (0:ℝ)≤14 by norm_num) hU
    hγ (fun t => phaseSmoothCountingCurve t-50) hi hCard hCount
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=phaseSmoothCountPrimitive) (fun x hx =>
    phaseSmoothCountPrimitive_hasDerivAt (by rw [uIcc_of_le hU] at hx; linarith [hx.1])) hi] at H
  refine H.trans ?_
  have h14 := phaseSmoothCountPrimitive_fourteen_nonpos
  have E : (phaseSmoothCount+50)*phaseU^2 - phaseSmoothCountPrimitive phaseU =
      phaseMomentUpper-1000 := by
    unfold phaseSmoothCount phaseSmoothCountPrimitive phaseMomentUpper
    field_simp [Real.pi_ne_zero] <;> ring
  linarith only [E,h14]

#print axioms phaseFiniteMoment_le_manuscriptUpper

end Nuttall
