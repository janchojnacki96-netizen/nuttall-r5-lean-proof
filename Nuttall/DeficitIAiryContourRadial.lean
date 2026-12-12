import Nuttall.DeficitIAiryContourLimit
import Nuttall.DeficitIAiryRadialMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Contour

open MeasureTheory Set Filter

noncomputable section

def radialDensity (k : ℕ) (r : ℝ) : ℝ :=
  r^k * Real.exp (-(r^3 / 3))

/-- Both ray directions have cube equal to -1. -/
theorem rayDir_cube
    (sgn : ℝ) (hs : sgn^2 = 1) :
    (rayDir sgn)^3 = -1 := by

  let x : ℂ :=
    ((sgn * Real.sqrt 3 : ℝ) : ℂ) *
      Complex.I

  have hr :
      (sgn * Real.sqrt 3)^2 = 3 := by
    rw [mul_pow, hs,
      Real.sq_sqrt
        (show (0 : ℝ) ≤ 3 by norm_num)] <;> ring

  have hx : x^2 = -3 := by
    dsimp [x]
    rw [mul_pow, ← Complex.ofReal_pow,
      hr, Complex.I_sq] <;> norm_num

  change ((1 + x) / 2)^3 = -1

  calc
    _ = (1 + 3*x + 3*x^2 + x*x^2) / 8 := by ring
    _ = -1 := by rw [hx]; ring

/-- Exact factorization on either radial ray. -/
theorem airy_ray_kernel_factor
    (k : ℕ) (sgn : ℝ)
    (hs : sgn^2 = 1) (r : ℝ) :
    Connector.kernel k ((r : ℂ) * rayDir sgn) =
      (rayDir sgn)^k *
        Complex.ofReal (radialDensity k r) := by

  have hp :
      ((1 / 3 : ℝ) : ℂ) *
          ((r : ℂ) * rayDir sgn)^3 =
        Complex.ofReal (-(r^3 / 3)) := by

    simp only [mul_pow, rayDir_cube sgn hs,
      Complex.ofReal_neg,
      Complex.ofReal_div,
      Complex.ofReal_pow,
      Complex.ofReal_one,
      Complex.ofReal_ofNat] <;> ring

  rw [Connector.kernel, hp]

  simp only [radialDensity,
    Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_exp, mul_pow] <;> ring

/-- Reuse the two already verified radial moments. -/
theorem radial_density_integrable
    (k : ℕ) (hk : k ≤ 1) :
    IntegrableOn (radialDensity k) (Ioi 0) := by

  interval_cases k
  · have h : radialDensity 0 = (fun r : ℝ => Real.exp (-(r^3 / 3))) := by
      funext r
      simp [radialDensity]
    rw [h]
    exact radial_integrable_zero
  · have h : radialDensity 1 = (fun r : ℝ => r * Real.exp (-(r^3 / 3))) := by
      funext r
      simp [radialDensity]
    rw [h]
    exact radial_integrable_one

/-- Absolute integrability on either radial ray. -/
theorem airy_ray_integrable
    (k : ℕ) (hk : k ≤ 1)
    (sgn : ℝ) (hs : sgn^2 = 1) :
    IntegrableOn
      (fun r : ℝ =>
        Connector.kernel k
          ((r : ℂ) * rayDir sgn))
      (Ioi 0) := by

  have hi :
      Integrable
        (fun r : ℝ =>
          Complex.ofReal (radialDensity k r))
        (volume.restrict (Ioi (0 : ℝ))) :=
    (radial_density_integrable k hk).ofReal

  change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
  simpa only [airy_ray_kernel_factor k sgn hs] using hi.const_mul ((rayDir sgn)^k)

/-- Preserve the real radial integral explicitly. -/
theorem airy_ray_integral_factor
    (k : ℕ) (sgn : ℝ)
    (hs : sgn^2 = 1) :
    (∫ r : ℝ in Ioi 0,
      Connector.kernel k
        ((r : ℂ) * rayDir sgn)) =
      (rayDir sgn)^k *
        Complex.ofReal
          (∫ r : ℝ in Ioi 0, radialDensity k r) := by

  simp only [airy_ray_kernel_factor k sgn hs, integral_const_mul]
  congr 1
  exact integral_complex_ofReal

/-- A common integrable Gaussian majorant
for both vertical moments. -/
private def verticalMajorant (a t : ℝ) : ℝ :=
  Real.exp (a^3 / 3) *
    ((1 + a^2) * Real.exp (-a*t^2) +
      t^2 * Real.exp (-a*t^2))

private theorem verticalMajorant_integrable
    (a : ℝ) (ha : 0 < a) :
    Integrable (verticalMajorant a) := by

  have h0 := integrable_exp_neg_mul_sq ha

  have h2 :
      Integrable
        (fun t : ℝ => t^2 * Real.exp (-a*t^2)) := by

    simpa only [Real.rpow_two] using
      (integrable_rpow_mul_exp_neg_mul_sq
        ha (s := (2 : ℝ)) (by norm_num))

  unfold verticalMajorant

  exact
    ((h0.const_mul (1 + a^2)).add h2).const_mul _

/-- The vertical bound uses the exact cubic real
part already proved in DeficitIAiryConnector. -/
private theorem vertical_kernel_bound
    (k : ℕ) (hk : k ≤ 1)
    (a t : ℝ) :
    ‖Connector.kernel k (Connector.point a t)‖ ≤
      verticalMajorant a t := by

  have hn := Connector.point_norm_sq a t

  have hp :
      ‖Connector.point a t‖^k ≤
        1 + a^2 + t^2 := by

    interval_cases k
    · simp only [pow_zero]
      nlinarith only [sq_nonneg a, sq_nonneg t]

    · simp only [pow_one]
      nlinarith only [
        hn,
        sq_nonneg (‖Connector.point a t‖ - 1 / 2)]

  rw [Connector.kernel, norm_mul, norm_pow,
    Complex.norm_exp, Connector.phase_re]

  rw [show a^3 / 3 - a*t^2 =
    a^3 / 3 + (-a)*t^2 by ring,
    Real.exp_add]

  calc
    _ ≤ (1 + a^2 + t^2) *
          (Real.exp (a^3 / 3) *
            Real.exp (-a*t^2)) :=
      mul_le_mul_of_nonneg_right hp
        (mul_nonneg
          (Real.exp_pos _).le
          (Real.exp_pos _).le)

    _ = _ := by unfold verticalMajorant; ring

/-- Absolute integrability on every positive
vertical line, for k = 0 and k = 1. -/
theorem airy_vertical_kernel_integrable
    (k : ℕ) (hk : k ≤ 1)
    (a : ℝ) (ha : 0 < a) :
    Integrable
      (fun t : ℝ =>
        Connector.kernel k (Connector.point a t)) := by

  have hc :
      Continuous
        (fun t : ℝ =>
          Connector.kernel k (Connector.point a t)) := by

    apply (airy_contour_kernel_differentiable k).continuous.comp
    unfold Connector.point
    fun_prop

  refine (verticalMajorant_integrable a ha).mono'
    hc.aestronglyMeasurable ?_

  exact Eventually.of_forall
    (fun t => vertical_kernel_bound k hk a t)

/-- The orientation factor is the same for both
moments, but comes from different ray powers. -/
theorem rayDir_pow_sub
    (k : ℕ) (hk : k ≤ 1) :
    (rayDir 1)^(k+1) -
      (rayDir (-1))^(k+1) =
        Complex.I * (Real.sqrt 3 : ℂ) := by

  interval_cases k <;>
    norm_num [rayDir, Complex.ofReal_neg] <;> ring

/-- The full vertical-to-radial identity.
All three integrability assumptions are discharged.
No Airy initial values are assumed. -/
theorem airy_vertical_radial_integral
    (k : ℕ) (hk : k ≤ 1)
    (a : ℝ) (ha : 0 < a) :
    (∫ t : ℝ,
      Connector.kernel k (Connector.point a t)) =
      (Real.sqrt 3 : ℂ) *
        Complex.ofReal
          (∫ r : ℝ in Ioi 0, radialDensity k r) := by

  have H :=
    airy_contour_limit_of_integrable
      k hk a ha
      (airy_vertical_kernel_integrable k hk a ha)
      (airy_ray_integrable k hk 1 (by norm_num))
      (airy_ray_integrable k hk (-1) (by norm_num))

  rw [airy_ray_integral_factor k 1 (by norm_num),
    airy_ray_integral_factor k (-1) (by norm_num)] at H

  let M : ℂ :=
    Complex.ofReal
      (∫ r : ℝ in Ioi 0, radialDensity k r)

  change Complex.I *
      (∫ t : ℝ,
        Connector.kernel k (Connector.point a t)) =
    rayDir 1 * ((rayDir 1)^k * M) -
      rayDir (-1) * ((rayDir (-1))^k * M) at H

  change
    (∫ t : ℝ,
      Connector.kernel k (Connector.point a t)) =
      (Real.sqrt 3 : ℂ) * M

  apply mul_left_cancel₀ Complex.I_ne_zero

  calc
    _ = rayDir 1 * ((rayDir 1)^k * M) -
          rayDir (-1) * ((rayDir (-1))^k * M) := H

    _ = ((rayDir 1)^(k+1) -
          (rayDir (-1))^(k+1)) * M := by
      simp only [pow_succ]
      ring

    _ = _ := by
      rw [rayDir_pow_sub k hk]
      ring

/-- The two normalized vertical moments,
including the minus sign from differentiation
with respect to the Airy parameter. -/
theorem airy_normalized_vertical_moments
    (a : ℝ) (ha : 0 < a) :
    ((1 / (2 * (Real.pi : ℂ))) *
        (∫ t : ℝ,
          Connector.kernel 0 (Connector.point a t)) =
      (Real.sqrt 3 : ℂ) / (2 * (Real.pi : ℂ)) *
        Complex.ofReal
          (∫ r : ℝ in Ioi 0,
            Real.exp (-(r^3 / 3)))) ∧
    (-(1 / (2 * (Real.pi : ℂ))) *
        (∫ t : ℝ,
          Connector.kernel 1 (Connector.point a t)) =
      -(Real.sqrt 3 : ℂ) / (2 * (Real.pi : ℂ)) *
        Complex.ofReal
          (∫ r : ℝ in Ioi 0,
            r * Real.exp (-(r^3 / 3)))) := by

  constructor

  · rw [airy_vertical_radial_integral
      0 (by decide) a ha]
    simp only [radialDensity, pow_zero, one_mul] <;>
      ring

  · rw [airy_vertical_radial_integral
      1 (by decide) a ha]
    simp only [radialDensity, pow_one] <;> ring

/-- Evaluate the normalized moments using the
previously verified Gamma evaluations. -/
theorem airy_normalized_vertical_gamma_moments
    (a : ℝ) (ha : 0 < a) :
    ((1 / (2 * (Real.pi : ℂ))) *
        (∫ t : ℝ,
          Connector.kernel 0 (Connector.point a t)) =
      (Real.sqrt 3 : ℂ) / (2 * (Real.pi : ℂ)) *
        Complex.ofReal
          ((3 : ℝ)^(-(2 / 3 : ℝ)) *
            Real.Gamma (1 / 3))) ∧
    (-(1 / (2 * (Real.pi : ℂ))) *
        (∫ t : ℝ,
          Connector.kernel 1 (Connector.point a t)) =
      -(Real.sqrt 3 : ℂ) / (2 * (Real.pi : ℂ)) *
        Complex.ofReal
          ((3 : ℝ)^(-(1 / 3 : ℝ)) *
            Real.Gamma (2 / 3))) := by

  have H := airy_normalized_vertical_moments a ha
  rw [radial_integral_zero, radial_integral_one] at H
  exact H

end

end Nuttall.DeficitI.Airy.Contour

#print axioms Nuttall.DeficitI.Airy.Contour.rayDir_cube
#print axioms Nuttall.DeficitI.Airy.Contour.airy_ray_kernel_factor
#print axioms Nuttall.DeficitI.Airy.Contour.airy_ray_integrable
#print axioms Nuttall.DeficitI.Airy.Contour.airy_vertical_kernel_integrable
#print axioms Nuttall.DeficitI.Airy.Contour.airy_vertical_radial_integral
#print axioms Nuttall.DeficitI.Airy.Contour.airy_normalized_vertical_gamma_moments
