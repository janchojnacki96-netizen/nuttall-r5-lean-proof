import Nuttall.DeficitIAiryPhysical
import Nuttall.DeficitIAiryContourRadial
import Nuttall.DeficitIAiryGammaNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy

open MeasureTheory

noncomputable section

/-- The two physical initial values follow
from the verified contour deformation. -/
theorem AiVertical_radial_initial_data :
    AiryRadialInitialData AiVertical := by

  have H :=
    Contour.airy_normalized_vertical_moments
      1 (by norm_num)

  unfold AiryRadialInitialData

  constructor

  · calc
      AiVertical 0 =
          (1 / (2 * (Real.pi : ℂ))) *
            (∫ t : ℝ,
              Connector.kernel 0 (Connector.point 1 t)) := by

        simp only [AiVertical,
          Majorant.kernel, Majorant.phase, Majorant.line,
          Connector.kernel, Connector.point,
          zero_mul, sub_zero, pow_zero, one_mul]

      _ = _ := H.1

  · have hfun :
        (fun t : ℝ => physicalFirstKernel 0 t) =
          fun t : ℝ =>
            -(Connector.kernel 1 (Connector.point 1 t)) := by

      funext t

      simp only [physicalFirstKernel,
        Majorant.kernel, Majorant.phase, Majorant.line,
        Connector.kernel, Connector.point,
        zero_mul, sub_zero, pow_one, neg_mul]

    calc
      deriv AiVertical 0 =
          AiVerticalFirst 0 :=
        AiVertical_deriv 0

      _ = -(1 / (2 * (Real.pi : ℂ))) *
          (∫ t : ℝ,
            Connector.kernel 1 (Connector.point 1 t)) := by

        unfold AiVerticalFirst
        rw [hfun, integral_neg]
        ring

      _ = _ := H.2

/-- Physical normalization: no initial-value
or Gamma-product assumption remains. -/
theorem AiVertical_initial_product :
    AiVertical 0 * deriv AiVertical 0 =
      -1 / (2 * (Real.pi : ℂ) *
        (Real.sqrt 3 : ℂ)) := by

  have H :=
    airy_radial_initial_gamma
      AiVertical AiVertical_radial_initial_data

  let A : ℝ :=
    (3 : ℝ)^(-(2 / 3 : ℝ)) *
      Real.Gamma (1 / 3)

  let B : ℝ :=
    (3 : ℝ)^(-(1 / 3 : ℝ)) *
      Real.Gamma (2 / 3)

  have h0 :
      AiVertical 0 =
        (Real.sqrt 3 : ℂ) /
          (2 * (Real.pi : ℂ)) * (A : ℂ) :=
    H.1

  have h1 :
      deriv AiVertical 0 =
        -(Real.sqrt 3 : ℂ) /
          (2 * (Real.pi : ℂ)) * (B : ℂ) :=
    H.2

  have hp :
      (3 : ℝ)^(-(2 / 3 : ℝ)) *
        (3 : ℝ)^(-(1 / 3 : ℝ)) =
        1 / 3 := by

    rw [← Real.rpow_add
          (by norm_num : (0 : ℝ) < 3),
        show -(2 / 3 : ℝ) + -(1 / 3 : ℝ) =
          -(1 : ℝ) by norm_num,
        Real.rpow_neg_one] <;> norm_num

  -- Reuse the verified Gamma reflection specialization.
  have hAB :
      A * B =
        (1 / 3 : ℝ) *
          (2 * Real.pi / Real.sqrt 3) := calc

    _ = ((3 : ℝ)^(-(2 / 3 : ℝ)) *
          (3 : ℝ)^(-(1 / 3 : ℝ))) *
        (Real.Gamma (1 / 3) *
          Real.Gamma (2 / 3)) := by
      unfold A B
      ring

    _ = _ := by rw [hp, gamma_thirds_product]

  have hABc :
      (A : ℂ) * (B : ℂ) =
        (1 / 3 : ℂ) *
          (2 * (Real.pi : ℂ) / (Real.sqrt 3 : ℂ)) := by

    simpa only [Complex.ofReal_mul,
      Complex.ofReal_div,
      Complex.ofReal_one,
      Complex.ofReal_ofNat] using
        congrArg Complex.ofReal hAB

  have hsquare :
      (Real.sqrt 3 : ℂ)^2 = 3 := by

    rw [← Complex.ofReal_pow,
      Real.sq_sqrt
        (by norm_num : (0 : ℝ) ≤ 3)] <;> norm_num

  have hs : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr
        (by norm_num : (0 : ℝ) < 3)).ne'

  have hpi : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

  rw [h0, h1]

  calc
    _ = -((Real.sqrt 3 : ℂ) /
          (2 * (Real.pi : ℂ)))^2 *
          ((A : ℂ) * (B : ℂ)) := by ring

    _ = _ := by
      rw [div_pow, hsquare, hABc]
      field_simp [hs, hpi] <;> ring

end

end Nuttall.DeficitI.Airy

#print axioms Nuttall.DeficitI.Airy.AiVertical_radial_initial_data
#print axioms Nuttall.DeficitI.Airy.AiVertical_initial_product
