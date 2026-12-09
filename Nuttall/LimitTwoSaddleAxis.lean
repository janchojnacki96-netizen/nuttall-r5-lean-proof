import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The imaginary-axis saddle equation of the normalized §11 phase.
The correction is a parameter: this does not assert the needed estimates for Mellin. -/

namespace Nuttall.LimitTwo

open Complex Set

noncomputable section

/-- The modeled complex derivative of the perturbed normalized phase. -/
def saddleSlope (b : ℂ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  z⁻¹ - Complex.log (-z / ((8 / Real.pi * Real.exp x : ℝ) : ℂ)) / 4 + b z

/-- The imaginary part on the positive imaginary axis does not depend on x. -/
def saddleAxisResidual (b : ℂ → ℂ) (y : ℝ) : ℝ :=
  -y⁻¹ + Real.pi / 8 + (b ((y : ℂ) * I)).im

theorem saddleSlope_axis (b : ℂ → ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (saddleSlope b ((y : ℂ) * I) x).re =
      (x - Real.log (y / (8 / Real.pi))) / 4 + (b ((y : ℂ) * I)).re ∧
    (saddleSlope b ((y : ℂ) * I) x).im = saddleAxisResidual b y := by
  let c : ℝ := 8 / Real.pi * Real.exp x
  have hc : 0 < c := by dsimp [c]; positivity
  have hbase : 0 < (8 / Real.pi : ℝ) := by positivity
  have haxis : -(y : ℂ) * I / (c : ℂ) = (((-(y / c) : ℝ) : ℂ) * I) := by
    push_cast
    ring
  have harg : arg (((( -(y / c) : ℝ) : ℂ)) * I) = -(Real.pi / 2) := by
    apply arg_eq_neg_pi_div_two_iff.mpr
    simp [div_pos hy hc]
  have hnorm : ‖((-(y / c) : ℝ) : ℂ) * I‖ = y / c := by
    simp [abs_of_pos hy, abs_of_pos hc]
  have hre : (((y : ℂ) * I)⁻¹).re = 0 := by
    simp [Complex.inv_re]
  have him : (((y : ℂ) * I)⁻¹).im = -y⁻¹ := by
    simp [Complex.inv_im, Complex.normSq_apply]
  have hlog : Real.log (y / c) = Real.log (y / (8 / Real.pi)) - x := by
    rw [show y / c = (y / (8 / Real.pi)) / Real.exp x by dsimp [c]; ring]
    rw [Real.log_div (div_ne_zero hy.ne' hbase.ne') (Real.exp_ne_zero x), Real.log_exp]
  have hdiv : ∀ w : ℂ, w / 4 = w * ((1 / 4 : ℝ) : ℂ) := by
    intro w
    push_cast
    ring
  unfold saddleSlope
  have ha : -((y : ℂ) * I) / (c : ℂ) = ((-(y / c) : ℝ) : ℂ) * I := by
    rw [← neg_mul, haxis]
  have hL : Complex.log (-((y : ℂ) * I) / (c : ℂ)) / 4 =
      Complex.log (((-(y / c) : ℝ) : ℂ) * I) * ((1 / 4 : ℝ) : ℂ) := by
    rw [ha, hdiv]
  rw [hL]
  constructor
  · simp only [Complex.add_re, Complex.sub_re, hre, Complex.mul_re, Complex.log_re,
      hnorm, hlog, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  · simp only [Complex.add_im, Complex.sub_im, him, Complex.mul_im, Complex.log_im,
      harg, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, saddleAxisResidual]
    ring

/-- The unique centered saddle on a positive vertical segment is found by IVT
for the scalar residual, then by solving the affine real-part equation. -/
theorem existsUnique_saddleSlope_axis (b : ℂ → ℂ) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u)
    (hc : ContinuousOn (saddleAxisResidual b) (Icc l u))
    (hm : StrictMonoOn (saddleAxisResidual b) (Icc l u))
    (hleft : saddleAxisResidual b l < 0) (hright : 0 < saddleAxisResidual b u) :
    ∃! p : ℝ × ℝ, p.1 ∈ Icc l u ∧ saddleSlope b ((p.1 : ℂ) * I) p.2 = 0 := by
  obtain ⟨y, hy, hz⟩ :=
    intermediate_value_Icc hlu hc (show 0 ∈ Icc (saddleAxisResidual b l)
      (saddleAxisResidual b u) from ⟨hleft.le, hright.le⟩)
  let x := Real.log (y / (8 / Real.pi)) - 4 * (b ((y : ℂ) * I)).re
  have hp := saddleSlope_axis b (hl.trans_le hy.1) x
  refine ⟨(y, x), ⟨hy, ?_⟩, ?_⟩
  · apply Complex.ext
    · rw [hp.1, Complex.zero_re]
      dsimp [x]
      ring
    · rw [hp.2, hz, Complex.zero_im]
  · rintro ⟨Y, X⟩ ⟨hY, hZ⟩
    have h := saddleSlope_axis b (hl.trans_le hY.1) X
    have hYeq : Y = y :=
      hm.injOn hY hy (by rw [← h.2, hZ, hz, Complex.zero_im])
    subst Y
    have hX := congrArg Complex.re hZ
    rw [h.1, Complex.zero_re] at hX
    congr 1
    dsimp [x]
    linarith

/-- Quantitative sufficient conditions for the axis root: the scalar correction
is smaller than the endpoint margins and its derivative is larger than
minus the derivative of the unperturbed residual. -/
theorem existsUnique_saddleSlope_axis_of_deriv (b : ℂ → ℂ) {l u : ℝ} {d : ℝ → ℝ}
    (hl : 0 < l) (hlu : l ≤ u)
    (hd : ∀ y ∈ Icc l u, HasDerivAt (fun v : ℝ => (b ((v : ℂ) * I)).im) (d y) y)
    (hsmall : ∀ y ∈ Icc l u, -(y ^ 2)⁻¹ < d y)
    (hleft : (b ((l : ℂ) * I)).im < l⁻¹ - Real.pi / 8)
    (hright : u⁻¹ - Real.pi / 8 < (b ((u : ℂ) * I)).im) :
    ∃! p : ℝ × ℝ, p.1 ∈ Icc l u ∧ saddleSlope b ((p.1 : ℂ) * I) p.2 = 0 := by
  have hD (y : ℝ) (hy : y ∈ Icc l u) :
      HasDerivAt (saddleAxisResidual b) ((y ^ 2)⁻¹ + d y) y := by
    have hi := hasDerivAt_inv (hl.trans_le hy.1).ne'
    unfold saddleAxisResidual
    simpa only [Pi.neg_apply, neg_neg] using ((hi.neg.add_const (Real.pi / 8)).fun_add (hd y hy))
  have hc : ContinuousOn (saddleAxisResidual b) (Icc l u) :=
    fun y hy => (hD y hy).continuousAt.continuousWithinAt
  refine existsUnique_saddleSlope_axis b hl hlu hc
    (strictMonoOn_of_deriv_pos (convex_Icc l u) hc ?_) ?_ ?_
  · intro y hy
    have hy' := interior_subset hy
    rw [(hD y hy').deriv]
    linarith [hsmall y hy']
  · unfold saddleAxisResidual
    linarith
  · unfold saddleAxisResidual
    linarith

end

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.saddleSlope_axis
#print axioms Nuttall.LimitTwo.existsUnique_saddleSlope_axis
#print axioms Nuttall.LimitTwo.existsUnique_saddleSlope_axis_of_deriv
