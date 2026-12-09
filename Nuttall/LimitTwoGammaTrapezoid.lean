import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! First exact steps for sector Stirling used in §11.3.
They do not assert a Gamma expansion. -/
namespace Nuttall.LimitTwo

open Complex Set MeasureTheory
open scoped Interval

/-- If the real-part ratio stays away from the negative real ray,
translation by a nonnegative real number remains uniformly separated
from zero at the needed sector scale. -/
theorem gamma_sector_translate_norm_lower {w : ℂ} {u η : ℝ}
    (hu : 0 ≤ u) (hη : 0 ≤ η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re) :
    Real.sqrt η*(‖w‖+u) ≤ ‖w+(u:ℂ)‖ := by
  have E : ‖w+(u:ℂ)‖^2=‖w‖^2+2*u*w.re+u^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,add_zero]
    ring
  have HP : 0 ≤ Real.sqrt η*(‖w‖+u) := by positivity
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt hη,E]
  have H1 := mul_le_mul_of_nonneg_left hw (show 0≤2*u by positivity)
  have H2 := mul_nonneg (sub_nonneg.mpr hη₁) (sq_nonneg (‖w‖-u))
  nlinarith only [H1,H2]

/-- The exact complex trapezoid identity on [0,1]. It exposes a bounded
polynomial weight multiplying the second derivative. -/
theorem complex_trapezoid_exact {f df ddf : ℝ → ℂ}
    (H₁ : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt f (df u) u)
    (H₂ : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf u) u)
    (HF : ContinuousOn ddf (Icc (0:ℝ) 1)) :
    (f 0+f 1)/2-(∫ u : ℝ in 0..1, f u) =
      (2:ℂ)⁻¹*(∫ u : ℝ in 0..1, (u:ℂ)*(1-(u:ℂ))*ddf u) := by
  let A (u : ℝ) : ℂ := (u:ℂ)*(1-(u:ℂ))
  let B (u : ℝ) : ℂ := 2*(u:ℂ)-1
  let G (u : ℝ) : ℂ := A u*df u+B u*f u
  have HA (u : ℝ) : HasDerivAt A (-B u) u := by
    have H := (((hasDerivAt_id (u:ℂ)).mul ((hasDerivAt_id (u:ℂ)).const_sub 1))).comp_ofReal
    convert H using 1
    · rfl
    · unfold B
      simp only [id_eq,one_mul,mul_neg,mul_one]
      ring
  have HB (u : ℝ) : HasDerivAt B (2:ℂ) u := by
    have H := (((hasDerivAt_id (u:ℂ)).const_mul (2:ℂ)).sub_const 1).comp_ofReal
    simpa [B] using H
  have HD (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt G (A u*ddf u+2*f u) u := by
    have H := ((HA u).mul (H₂ u hu)).add ((HB u).mul (H₁ u hu))
    convert H using 1 <;> ring
  have HI₁ : IntervalIntegrable (fun u => A u*ddf u) volume 0 1 := by
    have H : ContinuousOn A (uIcc (0:ℝ) 1) := by unfold A; fun_prop
    have H' : ContinuousOn ddf (uIcc (0:ℝ) 1) := by rwa [uIcc_of_le zero_le_one]
    exact (H.mul H').intervalIntegrable
  have HI₂ : IntervalIntegrable (fun u => 2*f u) volume 0 1 := by
    have H : ContinuousOn f (uIcc (0:ℝ) 1) := by
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      exact (H₁ u hu).continuousAt.continuousWithinAt
    exact (H.const_mul 2).intervalIntegrable
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => HD u (by rwa [uIcc_of_le zero_le_one] at hu)) (HI₁.add HI₂)
  rw [intervalIntegral.integral_add HI₁ HI₂,intervalIntegral.integral_const_mul] at H
  have E : G 1-G 0=f 0+f 1 := by
    unfold G A B
    norm_num
    <;> ring
  rw [E] at H
  change _ = (2:ℂ)⁻¹*(∫ u : ℝ in 0..1, A u*ddf u)
  linear_combination -(1/2:ℂ)*H

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.gamma_sector_translate_norm_lower
#print axioms Nuttall.LimitTwo.complex_trapezoid_exact
