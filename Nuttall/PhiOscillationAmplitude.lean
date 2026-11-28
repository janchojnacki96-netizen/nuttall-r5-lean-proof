import Nuttall.PhiOscillationGaussianLocal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Nuttall

open Complex

/-- The prefactor of the angular integrand divided by the square of the order. -/
noncomputable def phiOscillationSaddleAmplitude (k : ℝ) (a w : ℂ) (v : ℝ) : ℂ :=
  2*a^2*exp (9*(w*exp (I*(v:ℂ)))/4) -
    (3*a/(k:ℂ))*exp (5*(w*exp (I*(v:ℂ)))/4)

private theorem norm_exp_angular_le (b : ℝ) {W v : ℝ} {w : ℂ} (hw : ‖w‖ ≤ W) :
    ‖exp ((b:ℂ)*(w*exp (I*(v:ℂ))))‖ ≤ Real.exp (|b| *W) := by
  apply (Complex.norm_exp_le_exp_norm _).trans
  apply Real.exp_le_exp.mpr
  rw [norm_mul, norm_mul, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  simp only [zero_mul, mul_zero, sub_self, Real.exp_zero, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)

/-- The angular exponential varies at most linearly in the angular deviation
with constants uniform for bounded saddles. -/
private theorem norm_exp_angular_sub_le {b W v : ℝ} {w : ℂ} (hw : ‖w‖ ≤ W) :
    ‖exp ((b:ℂ)*(w*exp (I*(v:ℂ)))) - exp ((b:ℂ)*w)‖ ≤
      Real.exp (|b| *W) * ((|b| *W*|v|)*Real.exp (|b| *W*|v|)) := by
  let z := (b:ℂ)*w
  let d := z*(exp (I*(v:ℂ))-1)
  have hz : ‖z‖ ≤ |b| *W := by
    rw [show z = (b:ℂ)*w by rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg b)
  have hd : ‖d‖ ≤ |b| *W*|v| := by
    rw [show d = z*(exp (I*(v:ℂ))-1) by rfl, norm_mul]
    exact mul_le_mul hz (by simpa [Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := v))) (norm_nonneg _)
      ((norm_nonneg _).trans hz)
  have h₁ : ‖exp d - 1‖ ≤ ‖d‖*Real.exp ‖d‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp d 1
  have h₂ : ‖exp z‖ ≤ Real.exp (|b| *W) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hz)
  rw [show (b:ℂ)*(w*exp (I*(v:ℂ))) = z+d by dsimp [z,d]; ring,
    Complex.exp_add, ← mul_sub_one, norm_mul]
  exact mul_le_mul h₂
    (h₁.trans (mul_le_mul hd (Real.exp_le_exp.mpr hd) (Real.exp_nonneg _)
      ((norm_nonneg _).trans hd))) (norm_nonneg _) (Real.exp_nonneg _)

/-- Uniform error between the normalized prefactor and its leading value
at the saddle, on any bounded angular window. -/
theorem phiOscillationSaddle_amplitude_error {a w : ℂ} {A W k t v : ℝ}
    (ha : ‖a‖ ≤ A) (hw : ‖w‖ ≤ W) (hk : 0 < k) (hv : |v| ≤ t) :
    ‖phiOscillationSaddleAmplitude k a w v - 2*a^2*exp (9*w/4)‖ ≤
      2*A^2*Real.exp (9/4*W)*((9/4*W*t)*Real.exp (9/4*W*t)) +
        (3*A/k)*Real.exp (5/4*W) := by
  have hA := (norm_nonneg a).trans ha
  have hW := (norm_nonneg w).trans hw
  have ht0 := (abs_nonneg v).trans hv
  have h1 : ‖exp (9*(w*exp (I*(v:ℂ)))/4)-exp (9*w/4)‖ ≤
      Real.exp (9/4*W)*((9/4*W*|v|)*Real.exp (9/4*W*|v|)) := by
    have h := norm_exp_angular_sub_le (b := 9/4) (v := v) hw
    rw [abs_of_nonneg (show (0:ℝ) ≤ 9/4 by norm_num)] at h
    convert h using 1 <;> push_cast <;> ring_nf
  have h2 : ‖exp (5*(w*exp (I*(v:ℂ)))/4)‖ ≤ Real.exp (5/4*W) := by
    have h := norm_exp_angular_le (5/4) (v := v) hw
    rw [abs_of_nonneg (show (0:ℝ) ≤ 5/4 by norm_num)] at h
    convert h using 1 <;> push_cast <;> ring_nf
  have ht : 9/4*W*|v| ≤ 9/4*W*t := mul_le_mul_of_nonneg_left hv (by positivity)
  rw [phiOscillationSaddleAmplitude, sub_right_comm, ← mul_sub]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hk]
  apply add_le_add
  · have h3 := h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ht (Real.exp_le_exp.mpr ht) (Real.exp_nonneg _) (by positivity))
        (Real.exp_nonneg _))
    calc
      _ ≤ (2*A^2)*(Real.exp (9/4*W)*((9/4*W*t)*Real.exp (9/4*W*t))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha _) (by norm_num))
          h3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · exact mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by norm_num)) hk.le) h2 (norm_nonneg _) (by positivity)

/-- Uniform bound on the leading value of the normalized theta amplitude. -/
theorem phiOscillationSaddle_amplitude_center_le {a w : ℂ} {A W : ℝ}
    (ha : ‖a‖ ≤ A) (hw : ‖w‖ ≤ W) :
    ‖2*a^2*exp (9*w/4)‖ ≤ 2*A^2*Real.exp (9/4*W) := by
  have hA := (norm_nonneg a).trans ha
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
  have hp : ‖exp (9*w/4)‖ ≤ Real.exp (9/4*W) := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
    linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ha _) (by norm_num)) hp (norm_nonneg _) (by positivity)

#print axioms phiOscillationSaddle_amplitude_center_le
#print axioms phiOscillationSaddle_amplitude_error

end Nuttall
