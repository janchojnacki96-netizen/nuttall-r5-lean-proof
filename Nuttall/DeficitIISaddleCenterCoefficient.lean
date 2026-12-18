import Nuttall.DeficitIISaddleLocalBranch
import Nuttall.DeficitIIVerticalPhaseDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory

open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart

open scoped Interval

noncomputable section

/-- Exact imaginary part of the actual center
multiplier in Tempo §5, using B5. -/
theorem tempoSaddleH_im_exact
    {a b u h R e : ℝ}
    (hu : 0 < u)
    (hb : 0 < b)
    (ha : a = u - h) :
    (tempoSaddleH a b u h R e 0).im =
      Real.sqrt (2 * b) *
        ((2 / R) * (a / (a ^ 2 + b ^ 2)) +
          e * (∫ s in (0 : ℝ)..1,
            verticalKernel u h b s)) := by

  let A : ℂ :=
    (a : ℂ) + (b : ℂ) * Complex.I

  have hAre : A.re = a := by
    simp [A, Complex.mul_re]

  have hAim : |A.im| = b := by
    have hh : A.im = b := by
      simp [A, Complex.mul_im]
    rw [hh, abs_of_pos hb]

  have hM :=
    phaseM_re_vertical_exact
      (R := R) (ε := e) (w := A)
      hu hb ha hAre hAim

  rw [tempoSaddleH, rootFactor_zero]

  change
    (Complex.I *
      ((Real.sqrt (2 * b) : ℂ) *
        phaseM u h R e
          (A + Complex.I * 0))).im = _

  rw [mul_zero, add_zero,
    Complex.I_mul_im, Complex.mul_re]

  simp only [Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

  rw [hM]

/-- At the limiting parameters the B5 kernel
is the derivative of s/(1+s²). -/
theorem tempoSaddle_verticalKernel_limit
    (s : ℝ) :
    verticalKernel 1 1 2 s =
      (1 - s ^ 2) / (1 + s ^ 2) ^ 2 := by

  simp only [verticalKernel, verticalDenSq,
    one_mul]

  rw [show
    (1 - s ^ 2) ^ 2 + (s * 2) ^ 2 =
      (1 + s ^ 2) ^ 2 by ring]

/-- Exact integral giving the linear imaginary
coefficient in the center multiplier. -/
theorem tempoSaddle_verticalKernel_integral_half :
    (∫ s in (0 : ℝ)..1,
      verticalKernel 1 1 2 s) = 1 / 2 := by

  let f : ℝ → ℝ :=
    fun s => s / (1 + s ^ 2)

  have hder : ∀ s : ℝ,
      HasDerivAt f (verticalKernel 1 1 2 s) s := by

    intro s

    have hd :
        HasDerivAt
          (fun x : ℝ => 1 + x ^ 2)
          (2 * s) s := by
      simpa using
        (hasDerivAt_pow 2 s).const_add (1 : ℝ)

    have hn : 1 + s ^ 2 ≠ 0 := by
      positivity

    have hh :=
      (hasDerivAt_id' s).div hd hn

    change HasDerivAt f
      ((1 * (1 + s ^ 2) - s * (2 * s)) /
        (1 + s ^ 2) ^ 2) s at hh

    have hid :
        (1 * (1 + s ^ 2) - s * (2 * s)) /
          (1 + s ^ 2) ^ 2 =
        (1 - s ^ 2) / (1 + s ^ 2) ^ 2 := by
      congr 1 <;> ring

    rw [hid, ← tempoSaddle_verticalKernel_limit s]
      at hh

    exact hh

  have hfun :
      verticalKernel 1 1 2 =
        (fun s : ℝ =>
          (1 - s ^ 2) / (1 + s ^ 2) ^ 2) :=
    funext tempoSaddle_verticalKernel_limit

  have hcont :
      Continuous (verticalKernel 1 1 2) := by

    rw [hfun]

    have hnum :
        Continuous (fun s : ℝ => 1 - s ^ 2) := by
      fun_prop

    have hden :
        Continuous
          (fun s : ℝ => (1 + s ^ 2) ^ 2) := by
      fun_prop

    exact hnum.div hden (fun s => by positivity)

  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (fun s _ => hder s)
      (hcont.intervalIntegrable 0 1)

  norm_num [f] at hFTC
  simpa using hFTC

end

end Nuttall.DeficitII
