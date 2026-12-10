import Nuttall.DeficitIAirySaddleParity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

open MeasureTheory

noncomputable section

/-- Real Gaussian moments, retaining the exact
positive real parameter a. -/
def saddleRealMoment (a : ℝ) (n : ℕ) : ℝ :=
  ∫ t : ℝ, t^n * Real.exp (-a*t^2)

/-- The quadratic cosine bound evaluated at
the exact cubic angle t^3 / 3. -/
theorem cubic_cos_remainder_bound (t : ℝ) :
    abs (Real.cos (cubicAngle t) - 1) ≤
      t^6 / 18 := by

  have hc : Real.cos (cubicAngle t) ≤ 1 :=
    Real.cos_le_one _

  have hq :
      1 - (cubicAngle t)^2 / 2 ≤
        Real.cos (cubicAngle t) :=
    Real.one_sub_sq_div_two_le_cos

  calc
    abs (Real.cos (cubicAngle t) - 1) =
        1 - Real.cos (cubicAngle t) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hc)] <;>
        ring

    _ ≤ (cubicAngle t)^2 / 2 := by
      linarith only [hq]

    _ = t^6 / 18 := by
      unfold cubicAngle
      ring

/-- The extra factor t turns the cubic sine
bound into a fourth Gaussian moment. -/
theorem cubic_weighted_sin_bound (t : ℝ) :
    abs t * abs (Real.sin (cubicAngle t)) ≤
      t^4 / 3 := by

  have hs :
      abs (Real.sin (cubicAngle t)) ≤
        abs (cubicAngle t) :=
    Real.abs_sin_le_abs

  calc
    abs t * abs (Real.sin (cubicAngle t)) ≤
        abs t * abs (cubicAngle t) :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg t)

    _ = abs (t * cubicAngle t) := by
      rw [_root_.abs_mul]

    _ = abs (t^4 / 3) := by
      unfold cubicAngle
      congr 1
      ring

    _ = t^4 / 3 :=
      abs_of_nonneg (by positivity)

/-- Pointwise bound for the signed zeroth
remainder density. -/
theorem saddleR0Density_bound
    (s : ℂ) (t : ℝ) :
    ‖saddleR0Density s t‖ ≤
      (1 / 18 : ℝ) *
        (t^6 * Real.exp (-s.re*t^2)) := by

  rw [saddleR0Density_factor,
    norm_mul,
    Complex.norm_real,
    Real.norm_eq_abs,
    saddleGaussian,
    norm_cexp_neg_mul_sq]

  calc
    _ ≤ Real.exp (-s.re*t^2) *
          (t^6 / 18) :=
      mul_le_mul_of_nonneg_left
        (cubic_cos_remainder_bound t)
        (Real.exp_pos _).le

    _ = _ := by ring

/-- Pointwise bound for the signed sine density
in the first-moment remainder. -/
theorem saddleSinDensityOne_bound
    (s : ℂ) (t : ℝ) :
    ‖sinDensity s 1 t‖ ≤
      (1 / 3 : ℝ) *
        (t^4 * Real.exp (-s.re*t^2)) := by

  calc
    ‖sinDensity s 1 t‖ =
        Real.exp (-s.re*t^2) *
          (abs t *
            abs (Real.sin (cubicAngle t))) := by

      simp only [
        sinDensity,
        gaussianDensity,
        pow_one,
        norm_mul,
        Complex.norm_real,
        Real.norm_eq_abs,
        saddleGaussian,
        norm_cexp_neg_mul_sq
      ] <;> ring

    _ ≤ Real.exp (-s.re*t^2) *
          (t^4 / 3) :=
      mul_le_mul_of_nonneg_left
        (cubic_weighted_sin_bound t)
        (Real.exp_pos _).le

    _ = _ := by ring

/-- Pointwise bound for the entire signed
first-moment remainder density.

The sign in the actual density remains positive;
absolute values are used only in the estimate. -/
theorem saddleR1Density_bound
    (s : ℂ) (t : ℝ) :
    ‖s * saddleR0Density s t +
      sinDensity s 1 t‖ ≤

      ‖s‖ * ((1 / 18 : ℝ) *
        (t^6 * Real.exp (-s.re*t^2))) +

      (1 / 3 : ℝ) *
        (t^4 * Real.exp (-s.re*t^2)) := by

  calc
    _ ≤ ‖s * saddleR0Density s t‖ +
          ‖sinDensity s 1 t‖ :=
      norm_add_le _ _

    _ = ‖s‖ * ‖saddleR0Density s t‖ +
          ‖sinDensity s 1 t‖ := by
      rw [norm_mul]

    _ ≤ _ :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (saddleR0Density_bound s t)
          (norm_nonneg s))
        (saddleSinDensityOne_bound s t)

/-- Common passage from a pointwise Gaussian
majorant to a bound on the integral.

Integrability of the Gaussian moment is reused
from DeficitIAirySaddleParity. -/
private theorem norm_integral_le_gaussian_moment
    (f : ℝ → ℂ)
    (hf : Integrable f)
    (a : ℝ) (ha : 0 < a)
    (n : ℕ) (c : ℝ)
    (h : ∀ t : ℝ,
      ‖f t‖ ≤ c *
        (t^n * Real.exp (-a*t^2))) :
    ‖∫ t : ℝ, f t‖ ≤
      c * saddleRealMoment a n := by

  have hg :
      Integrable (fun t : ℝ =>
        c * (t^n * Real.exp (-a*t^2))) :=
    (saddle_real_moment_integrable
      a ha n).const_mul c

  calc
    ‖∫ t : ℝ, f t‖ ≤
        ∫ t : ℝ, ‖f t‖ :=
      norm_integral_le_integral_norm f

    _ ≤ ∫ t : ℝ,
          c * (t^n * Real.exp (-a*t^2)) :=
      integral_mono hf.norm hg h

    _ = c * saddleRealMoment a n := by
      rw [integral_const_mul, saddleRealMoment]

/-- Integrated zeroth remainder bound. -/
theorem saddleR0_bound
    (s : ℂ) (ha : 0 < s.re) :
    ‖saddleR0 s‖ ≤
      (1 / 18 : ℝ) *
        saddleRealMoment s.re 6 := by

  unfold saddleR0

  exact norm_integral_le_gaussian_moment
    (saddleR0Density s)
    (saddleR0Density_integrable s ha)
    s.re ha 6 (1 / 18)
    (saddleR0Density_bound s)

/-- Integrated sine correction for the first
moment. -/
theorem saddle_sin_moment_bound
    (s : ℂ) (ha : 0 < s.re) :
    ‖∫ t : ℝ, sinDensity s 1 t‖ ≤
      (1 / 3 : ℝ) *
        saddleRealMoment s.re 4 := by

  exact norm_integral_le_gaussian_moment
    (sinDensity s 1)
    (sinDensity_integrable s ha 1 (by decide))
    s.re ha 4 (1 / 3)
    (saddleSinDensityOne_bound s)

/-- Intermediate bound retaining the actual
size of R0. -/
theorem saddleR1_bound_of_R0
    (s : ℂ) (ha : 0 < s.re) :
    ‖saddleR1 s‖ ≤
      ‖s‖ * ‖saddleR0 s‖ +
        (1 / 3 : ℝ) *
          saddleRealMoment s.re 4 := by

  unfold saddleR1

  calc
    _ ≤ ‖s * saddleR0 s‖ +
          ‖∫ t : ℝ, sinDensity s 1 t‖ :=
      norm_add_le _ _

    _ = ‖s‖ * ‖saddleR0 s‖ +
          ‖∫ t : ℝ, sinDensity s 1 t‖ := by
      rw [norm_mul]

    _ ≤ _ :=
      add_le_add le_rfl
        (saddle_sin_moment_bound s ha)

/-- Integrated first-moment remainder bound,
using the same real Gaussian parameter Re s
in both moments. -/
theorem saddleR1_bound
    (s : ℂ) (ha : 0 < s.re) :
    ‖saddleR1 s‖ ≤

      ‖s‖ * ((1 / 18 : ℝ) *
        saddleRealMoment s.re 6) +

      (1 / 3 : ℝ) *
        saddleRealMoment s.re 4 := by

  refine (saddleR1_bound_of_R0 s ha).trans ?_

  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (saddleR0_bound s ha)
      (norm_nonneg s))
    le_rfl

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.cubic_cos_remainder_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.cubic_weighted_sin_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleR0Density_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleSinDensityOne_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleR1Density_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleR0_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleR1_bound
