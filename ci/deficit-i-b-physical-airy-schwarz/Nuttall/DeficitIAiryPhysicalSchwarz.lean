import Nuttall.DeficitIAiryPhysical
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Nuttall.DeficitI.Airy

open Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section

private theorem airy_integral_height_reversal (f : ℝ → ℂ) :
    (∫ t : ℝ, f (-t)) = ∫ t : ℝ, f t := by
  have H : (∫ t : ℝ, f ((-1:ℝ)*t)) = ∫ t : ℝ, f t := by
    rw [Measure.integral_comp_mul_left]
    simp
  simpa only [neg_mul, one_mul] using H

private theorem line_height_reversal (t : ℝ) :
    Majorant.line 1 (-t) = conj (Majorant.line 1 t) := by
  simp [Majorant.line, map_mul, Complex.conj_I, Complex.conj_ofReal] <;> ring

private theorem kernel_height_reversal (z : ℂ) (t : ℝ) :
    Majorant.kernel (conj z) 1 (-t) = conj (Majorant.kernel z 1 t) := by
  unfold Majorant.kernel Majorant.phase
  rw [line_height_reversal, ← Complex.exp_conj]
  simp [map_sub, map_mul, map_pow, Complex.conj_ofNat]

private theorem first_height_reversal (z : ℂ) (t : ℝ) :
    physicalFirstKernel (conj z) (-t) = conj (physicalFirstKernel z t) := by
  unfold physicalFirstKernel
  rw [line_height_reversal, kernel_height_reversal]
  simp [map_mul, map_neg]

/-- Real-height reversal of the actual vertical integral, not a
hypothesis about an arbitrary solution of the Airy equation. -/
theorem AiVertical_schwarz (z : ℂ) : AiVertical (conj z) = conj (AiVertical z) := by
  unfold AiVertical
  conv_lhs => rw [← airy_integral_height_reversal (Majorant.kernel (conj z) 1)]
  simp only [kernel_height_reversal, integral_conj, map_mul, map_div₀, map_one,
    Complex.conj_ofReal, Complex.conj_ofNat]

theorem AiVerticalFirst_schwarz (z : ℂ) :
    AiVerticalFirst (conj z) = conj (AiVerticalFirst z) := by
  unfold AiVerticalFirst
  conv_lhs => rw [← airy_integral_height_reversal (physicalFirstKernel (conj z))]
  simp only [first_height_reversal, integral_conj, map_mul, map_div₀, map_one,
    Complex.conj_ofReal, Complex.conj_ofNat]

theorem AiVertical_deriv_schwarz (z : ℂ) :
    deriv AiVertical (conj z) = conj (deriv AiVertical z) := by
  simp only [AiVertical_deriv, AiVerticalFirst_schwarz]

end
end Nuttall.DeficitI.Airy

#print axioms Nuttall.DeficitI.Airy.AiVertical_schwarz
#print axioms Nuttall.DeficitI.Airy.AiVerticalFirst_schwarz
#print axioms Nuttall.DeficitI.Airy.AiVertical_deriv_schwarz
