import Nuttall.FourierRectangleShift
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Nuttall

open Set Complex MeasureTheory Filter
open scoped Interval Topology

/-- An absolutely integrable contour can be shifted if the vertical
edge bounds tend to zero. This statement does not assume the contour
identity for the infinite integrals. -/
theorem fourier_wholeLine_shift_eq (f : ℂ → ℂ) (h : ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → ContinuousOn f (Icc (-R) R ×ℂ uIcc 0 h))
    (hd : ∀ R : ℝ, 0 ≤ R →
      DifferentiableOn ℂ f (Ioo (-R) R ×ℂ Ioo (min 0 h) (max 0 h)))
    (hreal : Integrable (fun x : ℝ => f (x:ℂ)))
    (hline : Integrable (fun x : ℝ => f ((x:ℂ)+(h:ℂ)*I)))
    (R₀ : ℝ) (A B : ℝ → ℝ)
    (ha : ∀ R : ℝ, R₀ ≤ R → ∀ y ∈ uIoc (0:ℝ) h, ‖f (((-R:ℝ):ℂ)+(y:ℂ)*I)‖ ≤ A R)
    (hb : ∀ R : ℝ, R₀ ≤ R → ∀ y ∈ uIoc (0:ℝ) h, ‖f ((R:ℂ)+(y:ℂ)*I)‖ ≤ B R)
    (hA : Tendsto A atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 0)) :
    (∫ x : ℝ, f (x:ℂ)) = ∫ x : ℝ, f ((x:ℂ)+(h:ℂ)*I) := by
  let L (R : ℝ) := ∫ x in -R..R, f (x:ℂ)
  let U (R : ℝ) := ∫ x in -R..R, f ((x:ℂ)+(h:ℂ)*I)
  have hL : Tendsto L atTop (𝓝 (∫ x : ℝ, f (x:ℂ))) :=
    intervalIntegral_tendsto_integral hreal tendsto_neg_atTop_atBot tendsto_id
  have hU : Tendsto U atTop (𝓝 (∫ x : ℝ, f ((x:ℂ)+(h:ℂ)*I))) :=
    intervalIntegral_tendsto_integral hline tendsto_neg_atTop_atBot tendsto_id
  have hE : Tendsto (fun R : ℝ => (A R+B R)*|h|) atTop (𝓝 0) := by
    simpa only [zero_add,zero_mul] using (hA.add hB).mul_const |h|
  have hZero : Tendsto (fun R => ‖L R-U R‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hE
    filter_upwards [eventually_ge_atTop (max (0:ℝ) R₀)] with R hR
    have hp : 0 ≤ R := (le_max_left _ _).trans hR
    have hn : R₀ ≤ R := (le_max_right _ _).trans hR
    exact norm_fourier_rectangle_shift_sub_le f (neg_le_self hp) (hc R hp) (hd R hp)
      (by simpa only [Complex.ofReal_neg] using ha R hn) (hb R hn)
  have HH := (hL.sub hU).norm
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique HH hZero))

noncomputable def fourierWitnessPhase (ω : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(ω:ℂ)*I*z)

theorem norm_fourierWitnessPhase (ω : ℝ) (z : ℂ) :
    ‖fourierWitnessPhase ω z‖ = Real.exp (ω*z.im) := by
  rw [fourierWitnessPhase,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

/-- On a translated horizontal line the Fourier weight has constant
modulus. Taking the shift opposite to the frequency gives the required
geometric decay. -/
theorem norm_fourier_shifted_phase_integral_le (f : ℂ → ℂ) {ω h M : ℝ}
    (hM : (∫ x : ℝ, ‖f ((x:ℂ)+(h:ℂ)*I)‖) ≤ M) :
    ‖∫ x : ℝ, f ((x:ℂ)+(h:ℂ)*I)*fourierWitnessPhase ω ((x:ℂ)+(h:ℂ)*I)‖ ≤
      M*Real.exp (ω*h) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,norm_fourierWitnessPhase,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le

theorem norm_fourier_shifted_phase_integral_decay (f : ℂ → ℂ) {ω h M : ℝ}
    (hM : (∫ x : ℝ, ‖f ((x:ℂ)+(h:ℂ)*I)‖) ≤ M)
    (hd : ω*h = -|ω|/4) :
    ‖∫ x : ℝ, f ((x:ℂ)+(h:ℂ)*I)*fourierWitnessPhase ω ((x:ℂ)+(h:ℂ)*I)‖ ≤
      M*Real.exp (-|ω|/4) := by
  rw [← hd]
  exact norm_fourier_shifted_phase_integral_le f hM

#print axioms fourier_wholeLine_shift_eq
#print axioms norm_fourier_shifted_phase_integral_decay

end Nuttall
