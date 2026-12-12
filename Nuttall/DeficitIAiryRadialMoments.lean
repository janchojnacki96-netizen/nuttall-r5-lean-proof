import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy

open MeasureTheory Set

noncomputable section

/-- Distinguish real powers from natural powers. -/
private theorem radial_rpow_three (r : ℝ) :
    r ^ (3 : ℝ) = r ^ (3 : ℕ) := by
  simpa using Real.rpow_natCast r 3

/-- Absolute integrability on the positive half-line.
The hypothesis s > -1 controls the origin. -/
theorem radial_moment_integrable
    (s : ℝ) (hs : -1 < s) :
    IntegrableOn
      (fun r : ℝ =>
        r ^ s * Real.exp (-(r^3 / 3)))
      (Ioi 0) := by

  have H :=
    integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (3 : ℝ))
      (s := s)
      (b := (1 / 3 : ℝ))
      hs
      (by norm_num)
      (by norm_num)

  have hfun :
      (fun r : ℝ =>
        r ^ s *
          Real.exp (-(1 / 3 : ℝ) * r ^ (3 : ℝ))) =
      (fun r : ℝ =>
        r ^ s * Real.exp (-(r^3 / 3))) := by
    funext r
    rw [radial_rpow_three r]
    rw [show -(1 / 3 : ℝ) * r^3 =
      -(r^3 / 3) by ring]

  rw [hfun] at H
  exact H

/-- Exact radial Gamma moment.
The substitution r^3 followed by scaling by 1/3
is equivalent to u = r^3 / 3. -/
theorem radial_moment_gamma
    (s : ℝ) (hs : -1 < s) :
    (∫ r : ℝ in Ioi 0,
      r ^ s * Real.exp (-(r^3 / 3))) =
      (3 : ℝ) ^ ((s - 2) / 3) *
        Real.Gamma ((s + 1) / 3) := by

  let a : ℝ := (s + 1) / 3

  have ha : 0 < a := by
    dsimp [a]
    linarith

  let g : ℝ → ℝ :=
    fun v => v ^ (a - 1) *
      Real.exp (-((1 / 3 : ℝ) * v))

  -- Exact exponent identity after applying
  -- the Jacobian 3 * r^2.
  have he :
      (3 : ℝ) - 1 + 3 * (a - 1) = s := by
    dsimp [a]
    ring

  have hpow (r : ℝ) (hr : 0 < r) :
      r ^ ((3 : ℝ) - 1) *
        (r ^ (3 : ℝ)) ^ (a - 1) = r ^ s := by
    rw [← Real.rpow_mul hr.le,
        ← Real.rpow_add hr, he]

  -- Pointwise equality of the transformed
  -- integrands on Ioi 0.
  have hpoint (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      ((3 : ℝ) * r ^ ((3 : ℝ) - 1)) •
          g (r ^ (3 : ℝ)) =
        3 * (r ^ s *
          Real.exp (-(r^3 / 3))) := by

    have hrpos : 0 < r := hr

    simp only [g, smul_eq_mul]

    calc
      _ = 3 *
          ((r ^ ((3 : ℝ) - 1) *
              (r ^ (3 : ℝ)) ^ (a - 1)) *
            Real.exp
              (-((1 / 3 : ℝ) * r ^ (3 : ℝ)))) := by
        ring

      _ = _ := by
        rw [hpow r hrpos, radial_rpow_three r]
        rw [show -((1 / 3 : ℝ) * r^3) =
          -(r^3 / 3) by ring]

  -- First change of variables: v = r^3.
  have hsub :=
    MeasureTheory.integral_comp_rpow_Ioi_of_pos
      (g := g)
      (p := (3 : ℝ))
      (by norm_num)

  -- Second change of variables: u = v / 3.
  have hgamma :
      (∫ v : ℝ in Ioi 0, g v) =
        (3 : ℝ)^a * Real.Gamma a := by
    have H :=
      Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := a)
        (r := (1 / 3 : ℝ))
        ha
        (by norm_num)

    simpa only [
      g,
      show (1 : ℝ) / (1 / 3) = 3 by norm_num
    ] using H

  have hscaled :
      (∫ r : ℝ in Ioi 0,
        3 * (r ^ s * Real.exp (-(r^3 / 3)))) =
        (3 : ℝ)^a * Real.Gamma a := calc

    _ = ∫ r : ℝ in Ioi 0,
          ((3 : ℝ) * r ^ ((3 : ℝ) - 1)) •
            g (r ^ (3 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi
        (fun r hr => (hpoint r hr).symm)

    _ = ∫ v : ℝ in Ioi 0, g v := hsub

    _ = _ := hgamma

  rw [integral_const_mul] at hscaled

  -- Remove exactly one factor of 3,
  -- coming from the Jacobian.
  calc
    _ = ((3 : ℝ)^a * Real.Gamma a) / 3 := by
      apply (eq_div_iff
        (by norm_num : (3 : ℝ) ≠ 0)).2
      rw [mul_comm]
      exact hscaled

    _ = (3 : ℝ)^(a - 1) * Real.Gamma a := by
      rw [Real.rpow_sub
          (by norm_num : (0 : ℝ) < 3),
        Real.rpow_one]
      ring

    _ = _ := by
      rw [show a - 1 = (s - 2) / 3 by
        dsimp [a]
        ring]

/-- Integrability of the zeroth radial moment. -/
theorem radial_integrable_zero :
    IntegrableOn
      (fun r : ℝ => Real.exp (-(r^3 / 3)))
      (Ioi 0) := by
  simpa only [Real.rpow_zero, one_mul] using
    radial_moment_integrable 0 (by norm_num)

/-- Integrability of the first radial moment. -/
theorem radial_integrable_one :
    IntegrableOn
      (fun r : ℝ => r * Real.exp (-(r^3 / 3)))
      (Ioi 0) := by
  simpa only [Real.rpow_one] using
    radial_moment_integrable 1 (by norm_num)

/-- Exact zeroth radial moment. -/
theorem radial_integral_zero :
    (∫ r : ℝ in Ioi 0, Real.exp (-(r^3 / 3))) =
      (3 : ℝ)^(-(2 / 3 : ℝ)) *
        Real.Gamma (1 / 3) := by

  simpa only [
    Real.rpow_zero,
    one_mul,
    show ((0 : ℝ) - 2) / 3 =
      -(2 / 3) by norm_num,
    show ((0 : ℝ) + 1) / 3 =
      1 / 3 by norm_num
  ] using radial_moment_gamma 0 (by norm_num)

/-- Exact first radial moment. -/
theorem radial_integral_one :
    (∫ r : ℝ in Ioi 0,
      r * Real.exp (-(r^3 / 3))) =
      (3 : ℝ)^(-(1 / 3 : ℝ)) *
        Real.Gamma (2 / 3) := by

  simpa only [
    Real.rpow_one,
    show ((1 : ℝ) - 2) / 3 =
      -(1 / 3) by norm_num,
    show ((1 : ℝ) + 1) / 3 =
      2 / 3 by norm_num
  ] using radial_moment_gamma 1 (by norm_num)

/-- Explicit contract for a future contour adapter.
This is a proposition, NOT an asserted property
of the vertical Airy construction. -/
def AiryRadialInitialData (f : ℂ → ℂ) : Prop :=
  (f 0 =
    (Real.sqrt 3 : ℂ) / (2 * (Real.pi : ℂ)) *
      (Complex.ofReal (∫ r : ℝ in Ioi 0, Real.exp (-(r^3 / 3))))) ∧
  (deriv f 0 =
    -(Real.sqrt 3 : ℂ) / (2 * (Real.pi : ℂ)) *
      (Complex.ofReal (∫ r : ℝ in Ioi 0, r * Real.exp (-(r^3 / 3)))))

/-- The Gamma values follow once the contour
adapter establishes the explicit radial data. -/
theorem airy_radial_initial_gamma
    (f : ℂ → ℂ)
    (h : AiryRadialInitialData f) :
    (f 0 =
      (Real.sqrt 3 : ℂ) / (2 * (Real.pi : ℂ)) *
        (↑((3 : ℝ)^(-(2 / 3 : ℝ)) *
          Real.Gamma (1 / 3)) : ℂ)) ∧
    (deriv f 0 =
      -(Real.sqrt 3 : ℂ) / (2 * (Real.pi : ℂ)) *
        (↑((3 : ℝ)^(-(1 / 3 : ℝ)) *
          Real.Gamma (2 / 3)) : ℂ)) := by

  unfold AiryRadialInitialData at h
  rw [radial_integral_zero, radial_integral_one] at h
  exact h

end

end Nuttall.DeficitI.Airy

