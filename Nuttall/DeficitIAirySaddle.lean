import Nuttall.DeficitIAiryPositiveLine
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

open MeasureTheory Filter

noncomputable section

def saddlePoint (s : ℂ) (t : ℝ) : ℂ :=
  s + (t : ℂ) * Complex.I

def saddlePrefactor (s : ℂ) : ℂ :=
  Complex.exp (-(2 / 3 : ℂ) * s^3)

def saddleGaussian (s : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-s * (t : ℂ)^2)

def saddleCubic (t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (t : ℂ)^3 / 3))

def saddleKernel (s : ℂ) (t : ℝ) : ℂ :=
  saddleGaussian s t * saddleCubic t

/-- Translation of the real integration parameter.
The sign of the translation is positive. -/
theorem line_translate (s : ℂ) (t : ℝ) :
    Majorant.line s.re (t + s.im) =
      saddlePoint s t := by

  simp only [Majorant.line, saddlePoint,
    Complex.ofReal_add]

  calc
    _ = ((s.re : ℂ) +
          (s.im : ℂ) * Complex.I) +
          (t : ℂ) * Complex.I := by ring
    _ = _ := by rw [Complex.re_add_im]

/-- Translation invariance of the whole-line
integral, independently of the Airy kernel. -/
theorem integral_translate_to_saddle
    (F : ℂ → ℂ) (s : ℂ) :
    (∫ t : ℝ, F (Majorant.line s.re t)) =
      ∫ t : ℝ, F (saddlePoint s t) := by

  calc
    _ = ∫ t : ℝ,
          F (Majorant.line s.re (t + s.im)) :=
      (integral_add_right_eq_self
        (fun t : ℝ => F (Majorant.line s.re t))
        s.im).symm

    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        exact congrArg F (line_translate s t)

/-- Exact cubic expansion at a stationary point. -/
theorem saddle_phase
    (z s : ℂ) (hs : s^2 = z) (t : ℝ) :
    ((1 / 3 : ℝ) : ℂ) *
        (saddlePoint s t)^3 -
      z * saddlePoint s t =
      -(2 / 3 : ℂ)*s^3 +
        (-s * (t : ℂ)^2) +
        (-(Complex.I * (t : ℂ)^3 / 3)) := by

  have hi3 : Complex.I^3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring

  rw [← hs]

  simp only [saddlePoint,
    Complex.ofReal_div,
    Complex.ofReal_one,
    Complex.ofReal_ofNat]

  calc
    _ = -(2 / 3 : ℂ)*s^3 +
          s * (t : ℂ)^2 * Complex.I^2 +
          (t : ℂ)^3 * Complex.I^3 / 3 := by
      ring

    _ = _ := by
      rw [Complex.I_sq, hi3]
      ring

/-- Exact factorization, valid for every natural
moment k. No approximation occurs. -/
theorem saddle_integrand_factor
    (z s : ℂ) (hs : s^2 = z)
    (k : ℕ) (t : ℝ) :
    VerticalShift.integrand z k (saddlePoint s t) =
      saddlePrefactor s *
        ((saddlePoint s t)^k * saddleKernel s t) := by

  unfold VerticalShift.integrand

  rw [saddle_phase z s hs t]

  unfold saddlePrefactor saddleKernel
    saddleGaussian saddleCubic

  rw [Complex.exp_add, Complex.exp_add]

  ring

theorem saddle_moment_integral
    (z s : ℂ) (hs : s^2 = z) (k : ℕ) :
    (∫ t : ℝ, VerticalShift.onLine z k s.re t) =
      saddlePrefactor s *
        (∫ t : ℝ,
          (saddlePoint s t)^k * saddleKernel s t) := by

  change
    (∫ t : ℝ,
      VerticalShift.integrand z k
        (Majorant.line s.re t)) = _

  rw [integral_translate_to_saddle
    (VerticalShift.integrand z k) s]

  simp only [
    saddle_integrand_factor z s hs k,
    integral_const_mul
  ]

/-- Exact saddle representation of the physical Ai. -/
theorem AiVertical_saddle
    (z s : ℂ) (hs : s^2 = z)
    (ha : 0 < s.re) :
    AiVertical z =
      ((1 / (2 * (Real.pi : ℂ))) *
        saddlePrefactor s) *
        (∫ t : ℝ, saddleKernel s t) := by

  have H :
      (∫ t : ℝ, Majorant.kernel z s.re t) =
        saddlePrefactor s *
          (∫ t : ℝ, saddleKernel s t) := by

    simpa only [
      VerticalShift.onLine,
      VerticalShift.integrand,
      Majorant.kernel, Majorant.phase,
      pow_zero, one_mul
    ] using saddle_moment_integral z s hs 0

  rw [AiVertical_eq_on_positive_line z s.re ha, H]
  ring

/-- Exact saddle representation of the derivative.
The negative normalization is preserved. -/
theorem AiVertical_deriv_saddle
    (z s : ℂ) (hs : s^2 = z)
    (ha : 0 < s.re) :
    deriv AiVertical z =
      (-(1 / (2 * (Real.pi : ℂ))) *
        saddlePrefactor s) *
        (∫ t : ℝ,
          saddlePoint s t * saddleKernel s t) := by

  have H :
      (∫ t : ℝ,
        Majorant.line s.re t *
          Majorant.kernel z s.re t) =
        saddlePrefactor s *
          (∫ t : ℝ,
            saddlePoint s t * saddleKernel s t) := by

    simpa only [
      VerticalShift.onLine,
      VerticalShift.integrand,
      Majorant.kernel, Majorant.phase,
      pow_one
    ] using saddle_moment_integral z s hs 1

  rw [AiVertical_deriv_eq_on_positive_line
    z s.re ha, H]

  ring

/-- The cubic oscillation has modulus exactly one. -/
theorem saddleCubic_norm (t : ℝ) :
    ‖saddleCubic t‖ = 1 := by

  have harg :
      -(Complex.I * (t : ℂ)^3 / 3) =
        Complex.I *
          Complex.ofReal (-(t^3 / 3)) := by

    simp only [
      Complex.ofReal_neg,
      Complex.ofReal_div,
      Complex.ofReal_pow,
      Complex.ofReal_ofNat
    ] <;> ring

  rw [saddleCubic, harg,
    Complex.norm_exp_I_mul_ofReal]

/-- Exact Gaussian modulus after factoring
out the saddle exponential. -/
theorem saddleKernel_norm
    (s : ℂ) (t : ℝ) :
    ‖saddleKernel s t‖ =
      Real.exp (-s.re * t^2) := by

  rw [saddleKernel, norm_mul,
    saddleCubic_norm, mul_one, saddleGaussian]

  exact norm_cexp_neg_mul_sq s t

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.integral_translate_to_saddle
#print axioms Nuttall.DeficitI.Airy.Saddle.saddle_phase
#print axioms Nuttall.DeficitI.Airy.Saddle.AiVertical_saddle
#print axioms Nuttall.DeficitI.Airy.Saddle.AiVertical_deriv_saddle
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleKernel_norm
