import Nuttall.PhiOscillationGaussianScale
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Nuttall

open Complex

/-- The Gaussian factor has the principal square-root normalization
appearing in the preprint. -/
theorem phiOscillation_gaussian_factor_eq {q : ℂ} (hq : 0 < q.re) :
    ((2*(Real.pi:ℂ))/q)^(1/2:ℂ) =
      (2*(Real.pi:ℂ))/((2*(Real.pi:ℂ))*q)^(1/2:ℂ) := by
  let b := 2*Real.pi
  have hb : 0 < b := by unfold b; positivity
  have hbc : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have harg : q.arg ≠ Real.pi := (Complex.arg_lt_pi_iff.mpr (Or.inl hq.le)).ne
  have hcast : (b:ℂ) = 2*(Real.pi:ℂ) := by dsimp [b]; push_cast; rfl
  rw [← hcast, cpow_def_of_ne_zero (div_ne_zero hbc hq0) (1/2:ℂ),
    cpow_def_of_ne_zero (mul_ne_zero hbc hq0) (1/2:ℂ),
    div_eq_mul_inv (b:ℂ) q, log_ofReal_mul hb (inv_ne_zero hq0),
    log_inv q harg, log_ofReal_mul hb hq0, ← exp_log hbc, ← exp_sub,
    Complex.ofReal_log hb.le]
  congr 1
  ring

/-- The leading amplitude in the local expansion of the theta coefficient. -/
noncomputable def phiOscillationLeadingAmplitude (a : ℝ) (w : ℂ) : ℂ :=
  2*(a:ℂ)^2*exp (9*w/4) / ((2*(Real.pi:ℂ))*(1+w))^(1/2:ℂ)

theorem phiOscillationLeadingAmplitude_ne_zero {a : ℝ} {w : ℂ}
    (ha : a ≠ 0) (hw : 0 < (1+w).re) :
    phiOscillationLeadingAmplitude a w ≠ 0 := by
  have ha0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha
  have hw0 : 1+w ≠ 0 := by intro h; simp [h] at hw
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold phiOscillationLeadingAmplitude
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha0)) (exp_ne_zero _))
    (cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (mul_ne_zero (by norm_num) hp) hw0)))

/-- Continuity of the leading amplitude requires only that the curvature
remain in the open right half-plane at the central point. -/
theorem continuousAt_phiOscillationLeadingAmplitude {a : ℝ → ℝ} {w : ℝ → ℂ} {x : ℝ}
    (ha : ContinuousAt a x) (hw : ContinuousAt w x) (hc : 0 < (1+w x).re) :
    ContinuousAt (fun y => phiOscillationLeadingAmplitude (a y) (w y)) x := by
  let b (y : ℝ) := (2*(Real.pi:ℂ))*(1+w y)
  have hb : ContinuousAt b x := by unfold b; fun_prop
  have hbpos : 0 < (b x).re := by
    dsimp [b]
    rw [show 2*(Real.pi:ℂ) = ((2*Real.pi:ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    positivity
  have hslit : b x ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hbpos)
  have hsqrt := (continuousAt_cpow_const (b := 1/2) hslit).comp hb
  have hden : (b x)^(1/2:ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hslit))
  exact (show ContinuousAt (fun y => 2*(a y:ℂ)^2*exp (9*w y/4)) x by fun_prop).div hsqrt hden

/-- The factorial-free coefficient scale written with the exponent 3/2. -/
theorem phiOscillation_gaussian_order_scale {k : ℝ} (hk : 0 < k) :
    k^2/Real.sqrt k = k^(3/2:ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hk]
  congr 1
  norm_num

#print axioms phiOscillation_gaussian_factor_eq
#print axioms phiOscillationLeadingAmplitude_ne_zero
#print axioms continuousAt_phiOscillationLeadingAmplitude
#print axioms phiOscillation_gaussian_order_scale

end Nuttall
