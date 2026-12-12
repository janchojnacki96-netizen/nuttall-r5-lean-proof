import Nuttall.DeficitIAiryVerticalShift

namespace Nuttall.DeficitI.Airy

open MeasureTheory

noncomputable section

theorem AiVertical_eq_on_positive_line
    (z : ℂ) (a : ℝ) (ha : 0 < a) :
    AiVertical z =
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ t : ℝ, Majorant.kernel z a t) := by

  have H :=
    VerticalShift.vertical_integral_independent
      z 0 (by decide) 1 a (by norm_num) ha

  unfold AiVertical

  congr 1

  simpa only [
    VerticalShift.onLine,
    VerticalShift.integrand,
    Majorant.kernel, Majorant.phase,
    pow_zero, one_mul
  ] using H

theorem AiVertical_deriv_eq_on_positive_line
    (z : ℂ) (a : ℝ) (ha : 0 < a) :
    deriv AiVertical z =
      -(1 / (2 * (Real.pi : ℂ))) *
        (∫ t : ℝ,
          Majorant.line a t *
            Majorant.kernel z a t) := by

  have H :=
    VerticalShift.vertical_integral_independent
      z 1 (by decide) 1 a (by norm_num) ha

  have H' :
      (∫ t : ℝ, Majorant.line 1 t *
        Majorant.kernel z 1 t) =
      ∫ t : ℝ, Majorant.line a t *
        Majorant.kernel z a t := by

    simpa only [
      VerticalShift.onLine,
      VerticalShift.integrand,
      Majorant.kernel, Majorant.phase,
      pow_one
    ] using H

  rw [AiVertical_deriv]

  unfold AiVerticalFirst physicalFirstKernel

  simp only [neg_mul, integral_neg]

  rw [H']
  ring

end

end Nuttall.DeficitI.Airy

#print axioms Nuttall.DeficitI.Airy.AiVertical_eq_on_positive_line
#print axioms Nuttall.DeficitI.Airy.AiVertical_deriv_eq_on_positive_line
