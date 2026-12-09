import Nuttall.PhiBargmannAngularBessel

namespace Nuttall

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

/-- Express the torus L² norm as the integral required by the
radial step, without identifying or approximating the Fourier data. -/
theorem bargmannAngular_L2_norm_sq (f : Lp ℂ 2 (bargmannAngularMeasure (T:=T))) :
    ‖f‖^2 = ∫ z : AddCircle T × AddCircle T, ‖f z‖^2 ∂bargmannAngularMeasure := by
  calc
    ‖f‖^2 = (RCLike.re : ℂ → ℝ) (inner ℂ f f) := norm_sq_eq_re_inner f
    _ = (RCLike.re : ℂ → ℝ) (∫ z, inner ℂ (f z) (f z) ∂bargmannAngularMeasure) :=
      congrArg (RCLike.re : ℂ → ℝ) (MeasureTheory.L2.inner_def f f)
    _ = ∫ z, (RCLike.re : ℂ → ℝ) (inner ℂ (f z) (f z)) ∂bargmannAngularMeasure :=
      (integral_re (𝕜 := ℂ) (MeasureTheory.L2.integrable_inner f f)).symm
    _ = _ := by simp only [← norm_sq_eq_re_inner]

theorem bargmannAngular_finiteBessel_integral (s : Finset (ℤ × ℤ))
    (f : Lp ℂ 2 (bargmannAngularMeasure (T:=T))) :
    (∑ i ∈ s, ‖inner ℂ (bargmannAngularModeLp i) f‖^2) ≤
      ∫ z : AddCircle T × AddCircle T, ‖f z‖^2 ∂bargmannAngularMeasure :=
  (bargmannAngular_finiteBessel s f).trans_eq (bargmannAngular_L2_norm_sq f)

#print axioms bargmannAngular_finiteBessel_integral

end
end Nuttall
