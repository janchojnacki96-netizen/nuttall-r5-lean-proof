module

public import Nuttall.DeficitIHilbertFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

namespace Nuttall.DeficitI

open MeasureTheory Set
open scoped FourierTransform

private theorem hilbertSine_short_interval_bound {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    |∫ x in a..b, Real.sin x / x| ≤ b - a := by
  rw [← hilbertSinc_integral_eq_sine ha hab]
  have h :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := Real.sinc) (a := a) (b := b) (C := 1) (by
        intro x hx
        rw [Real.norm_eq_abs]
        exact Real.abs_sinc_le_one x)
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab), one_mul] using h

/-- Uniform finite-cutoff bound, without evaluating the Dirichlet integral. -/
theorem hilbertSine_interval_bound {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    |∫ x in a..b, Real.sin x / x| ≤ 3 := by
  by_cases hb : b ≤ 1
  · exact (hilbertSine_short_interval_bound ha.le hab).trans
      (by linarith only [ha, hb])
  · by_cases ha1 : 1 ≤ a
    · have h : 2 / a ≤ 2 :=
        (div_le_iff₀ ha).2 (by linarith only [ha1])
      exact (hilbertSine_tail_bound ha hab).trans
        (h.trans (by norm_num))
    · have ha' : a ≤ 1 := (lt_of_not_ge ha1).le
      have hb' : 1 ≤ b := (lt_of_not_ge hb).le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (Real.continuous_sinc.intervalIntegrable (μ := volume) a 1)
        (Real.continuous_sinc.intervalIntegrable (μ := volume) 1 b)
      rw [hilbertSinc_integral_eq_sine ha.le ha',
        hilbertSinc_integral_eq_sine zero_le_one hb',
        hilbertSinc_integral_eq_sine ha.le hab] at hsplit
      rw [← hsplit]
      calc
        _ ≤ |∫ x in a..1, Real.sin x / x| +
              |∫ x in (1 : ℝ)..b, Real.sin x / x| :=
          abs_add_le _ _
        _ ≤ (1 - a) + 2 / 1 :=
          add_le_add (hilbertSine_short_interval_bound ha.le ha')
            (hilbertSine_tail_bound zero_lt_one hb')
        _ ≤ 3 := by linarith only [ha]

/-- Uniform in the physical frequency, including zero. -/
theorem hilbertSine_frequency_bound (freq : ℝ) {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) :
    |∫ x in ε..R, Real.sin (freq * x) / x| ≤ 3 := by
  by_cases hf : freq = 0
  · subst freq
    rw [hilbertSine_frequency_zero]
    norm_num
  · have ha : 0 < |freq| := abs_pos.mpr hf
    have hs : |Real.sign freq| = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero freq hf with hn | hp
      · simp [hn]
      · simp [hp]
    rw [hilbertSine_frequency_change, abs_mul, hs, one_mul]
    exact hilbertSine_interval_bound (mul_pos ha hε)
      (mul_le_mul_of_nonneg_left hεR ha.le)

/-- At equal cutoffs the kernel is zero a.e., and its Fourier integral vanishes. -/
theorem hilbertTruncated_fourier_same {ε : ℝ}
    (hε : 0 < ε) (ξ : ℝ) :
    𝓕 (hilbertTruncatedKernel ε ε) ξ = 0 := by
  rw [hilbertTruncated_fourier_eq hε le_rfl ξ]
  simp

/-- Uniform multiplier bound for the actual truncated kernel. -/
theorem hilbertTruncated_fourier_norm_le {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (ξ : ℝ) :
    ‖𝓕 (hilbertTruncatedKernel ε R) ξ‖ ≤ 6 := by
  by_cases hsame : ε = R
  · subst R
    rw [hilbertTruncated_fourier_same hε ξ, norm_zero]
    norm_num
  · by_cases hξ : ξ = 0
    · subst ξ
      rw [hilbertTruncated_fourier_zero hε hεR, norm_zero]
      norm_num
    · rw [hilbertTruncated_fourier_eq hε hεR ξ]
      simp only [norm_mul, norm_neg, Complex.norm_two,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ 2 * 3 := mul_le_mul_of_nonneg_left
          (hilbertSine_frequency_bound (2 * Real.pi * ξ) hε hεR)
          (by norm_num)
        _ = 6 := by norm_num

end Nuttall.DeficitI
