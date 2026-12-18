import Nuttall.DeficitIAirySaddleRemainderBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

open MeasureTheory

noncomputable section

/-- Derivative of the Gaussian moment primitive. -/
private theorem gaussian_moment_hasDerivAt
    (a : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun x : ℝ =>
        x^(n+1) * Real.exp (-a*x^2))
      (((n : ℝ)+1) *
          (t^n * Real.exp (-a*t^2)) -
        (2*a) *
          (t^(n+2) * Real.exp (-a*t^2))) t := by

  have hp :
      HasDerivAt
        (fun x : ℝ => x^(n+1))
        (((n : ℝ)+1)*t^n) t := by
    change HasDerivAt ((id : ℝ → ℝ) ^ (n+1)) _ _
    simpa [id_eq] using (hasDerivAt_id t).pow (n+1)

  have hq :
      HasDerivAt
        (fun x : ℝ => -a*x^2)
        (-a*(2*t)) t := by
    simpa [id_eq] using
      ((hasDerivAt_id t).pow 2).const_mul (-a)

  have H := hp.mul hq.exp

  have heq :
      (((n : ℝ)+1)*t^n) *
          Real.exp (-a*t^2) +
        t^(n+1) *
          (Real.exp (-a*t^2)*(-a*(2*t))) =
      ((n : ℝ)+1) *
          (t^n * Real.exp (-a*t^2)) -
        (2*a) *
          (t^(n+2) * Real.exp (-a*t^2)) := by

    rw [pow_succ t n, pow_add t n 2]
    ring

  rw [heq] at H
  exact H

/-- Exact Gaussian recurrence from whole-line FTC.
Both boundary values are handled by integrability. -/
theorem saddleRealMoment_recurrence
    (a : ℝ) (ha : 0 < a) (n : ℕ) :
    saddleRealMoment a (n+2) =
      (((n : ℝ)+1) * saddleRealMoment a n) /
        (2*a) := by

  have h1 :=
    (saddle_real_moment_integrable
      a ha n).const_mul ((n : ℝ)+1)

  have h2 :=
    (saddle_real_moment_integrable
      a ha (n+2)).const_mul (2*a)

  have H :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (gaussian_moment_hasDerivAt a n)
      (h1.sub' h2)
      (saddle_real_moment_integrable a ha (n+1))

  rw [integral_sub h1 h2] at H
  simp only [integral_const_mul] at H

  change
    ((n : ℝ)+1) * saddleRealMoment a n -
      (2*a) * saddleRealMoment a (n+2) = 0 at H

  apply (eq_div_iff
    (show 2*a ≠ 0 by positivity)).2

  rw [mul_comm]
  exact (sub_eq_zero.mp H).symm

/-- Existing Gaussian integral, without Gamma. -/
theorem saddleRealMoment_zero (a : ℝ) :
    saddleRealMoment a 0 =
      Real.sqrt (Real.pi / a) := by
  simpa only [saddleRealMoment, pow_zero, one_mul]
    using integral_gaussian a

theorem saddleRealMoment_two
    (a : ℝ) (ha : 0 < a) :
    saddleRealMoment a 2 =
      Real.sqrt (Real.pi / a) / (2*a) := by

  simpa [saddleRealMoment_zero] using
    saddleRealMoment_recurrence a ha 0

/-- Exact fourth Gaussian moment. -/
theorem saddleRealMoment_four
    (a : ℝ) (ha : 0 < a) :
    saddleRealMoment a 4 =
      3 * Real.sqrt (Real.pi / a) /
        (4*a^2) := by

  have H :
      saddleRealMoment a 4 =
        3 * saddleRealMoment a 2 / (2*a) := by
    have h := saddleRealMoment_recurrence a ha 2
    norm_num at h
    exact h

  rw [H, saddleRealMoment_two a ha]

  field_simp [ha.ne'] <;> ring

/-- Exact sixth Gaussian moment. -/
theorem saddleRealMoment_six
    (a : ℝ) (ha : 0 < a) :
    saddleRealMoment a 6 =
      15 * Real.sqrt (Real.pi / a) /
        (8*a^3) := by

  have H :
      saddleRealMoment a 6 =
        5 * saddleRealMoment a 4 / (2*a) := by
    have h := saddleRealMoment_recurrence a ha 4
    norm_num at h
    exact h

  rw [H, saddleRealMoment_four a ha]

  field_simp [ha.ne'] <;> ring

/-- Absolute zeroth remainder, with the exact
Gaussian moment substituted. -/
theorem saddleR0_explicit_bound
    (s : ℂ) (ha : 0 < s.re) :
    ‖saddleR0 s‖ ≤
      (5 / 48 : ℝ) *
        Real.sqrt (Real.pi / s.re) / s.re^3 := by

  calc
    _ ≤ (1 / 18 : ℝ) *
          saddleRealMoment s.re 6 :=
      saddleR0_bound s ha

    _ = _ := by
      rw [saddleRealMoment_six s.re ha]
      ring

/-- Absolute first remainder. Both Gaussian
moments retain exactly the same parameter Re s. -/
theorem saddleR1_explicit_bound
    (s : ℂ) (ha : 0 < s.re) :
    ‖saddleR1 s‖ ≤

      ‖s‖ * ((5 / 48 : ℝ) *
        Real.sqrt (Real.pi / s.re) / s.re^3) +

      (1 / 4 : ℝ) *
        Real.sqrt (Real.pi / s.re) / s.re^2 := by

  calc
    _ ≤ ‖s‖ * ((1 / 18 : ℝ) *
          saddleRealMoment s.re 6) +
        (1 / 3 : ℝ) *
          saddleRealMoment s.re 4 :=
      saddleR1_bound s ha

    _ = _ := by
      rw [saddleRealMoment_six s.re ha,
        saddleRealMoment_four s.re ha]
      ring

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.saddleRealMoment_recurrence
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleRealMoment_four
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleRealMoment_six
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleR0_explicit_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleR1_explicit_bound
