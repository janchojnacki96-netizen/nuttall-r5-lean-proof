module

public import Nuttall.DeficitIHilbertJointLimit
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

namespace Nuttall.DeficitI

open MeasureTheory Set Filter
open scoped Topology

private theorem hilbertSine_frequency_change_pos {freq : ℝ}
    (hfreq : 0 < freq) (ε R : ℝ) :
    (∫ x in ε..R, Real.sin (freq * x) / x) =
      ∫ x in freq * ε..freq * R, Real.sin x / x := by
  calc
    _ = ∫ x in ε..R, freq * (Real.sin (freq * x) / (freq * x)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · field_simp [hfreq.ne', hx0] <;> ring
    _ = freq * (∫ x in ε..R, Real.sin (freq * x) / (freq * x)) :=
      intervalIntegral.integral_const_mul freq _
    _ = _ := by
      simpa only [smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_left
          (a := ε) (b := R)
          (fun x : ℝ => Real.sin x / x) freq)

@[simp] theorem hilbertSine_frequency_zero (ε R : ℝ) :
    (∫ x in ε..R, Real.sin (0 * x) / x) = 0 := by
  simp

/-- Signed scaling with nonnegative dilation,
including the zero frequency. -/
theorem hilbertSine_frequency_change (freq ε R : ℝ) :
    (∫ x in ε..R, Real.sin (freq * x) / x) =
      Real.sign freq *
        (∫ x in |freq| * ε..|freq| * R, Real.sin x / x) := by
  by_cases hfreq : freq = 0
  · subst freq
    simp
  · calc
      _ = ∫ x in ε..R,
          Real.sign freq * (Real.sin (|freq| * x) / x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rcases lt_or_gt_of_ne hfreq with hn | hp
        · simp only [Real.sign_of_neg hn,
            abs_of_neg hn, neg_mul, Real.sin_neg,
            neg_div, one_mul, neg_neg]
        · simp only [Real.sign_of_pos hp,
            abs_of_pos hp, one_mul]
      _ = Real.sign freq *
          (∫ x in ε..R, Real.sin (|freq| * x) / x) :=
        intervalIntegral.integral_const_mul
          (Real.sign freq) _
      _ = _ := by
        rw [hilbertSine_frequency_change_pos
          (abs_pos.mpr hfreq) ε R]

/-- One scalar constant for all frequencies;
quantitative error and joint cutoff convergence. -/
theorem hilbertSine_frequency_limit :
    ∃ D : ℝ, |D| ≤ 3 ∧
      (∀ freq ε R : ℝ, freq ≠ 0 → 0 < ε → ε ≤ R →
        |(∫ x in ε..R, Real.sin (freq * x) / x) -
          Real.sign freq * D| ≤
          |freq| * ε + 2 / (|freq| * R)) ∧
      ∀ freq : ℝ, Tendsto
        (fun p : ℝ × ℝ =>
          ∫ x in p.1..p.2, Real.sin (freq * x) / x)
        ((𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ))
        (𝓝 (Real.sign freq * D)) := by
  obtain ⟨D, hD, herr, hlim⟩ :=
    hilbertSine_joint_limit_filter
  refine ⟨D, hD, ?_, ?_⟩
  · intro freq ε R hfreq hε hεR
    have ha : 0 < |freq| := abs_pos.mpr hfreq
    have hs : |Real.sign freq| = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero freq hfreq
        with hn | hp
      · simp [hn]
      · simp [hp]
    rw [hilbertSine_frequency_change,
      ← mul_sub, abs_mul, hs, one_mul]
    exact herr (|freq| * ε) (|freq| * R)
      (mul_pos ha hε)
      (mul_le_mul_of_nonneg_left hεR ha.le)
  · intro freq
    by_cases hfreq : freq = 0
    · subst freq
      simpa only [hilbertSine_frequency_zero,
        Real.sign_zero, zero_mul, Real.sin_zero, zero_div, intervalIntegral.integral_zero] using
        (tendsto_const_nhds :
          Tendsto (fun _ : ℝ × ℝ => (0 : ℝ))
            ((𝓝[>] (0 : ℝ)) ×ˢ
              (atTop : Filter ℝ)) (𝓝 0))
    · have ha : 0 < |freq| := abs_pos.mpr hfreq
      have hscale0 :
          Tendsto (fun x : ℝ => |freq| * x)
            (𝓝[>] (0 : ℝ))
            (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hi : Tendsto (fun x : ℝ => x)
              (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa only [mul_zero] using
            (Filter.Tendsto.const_mul |freq| hi)
        · have he : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
              0 < x := self_mem_nhdsWithin
          exact he.mono fun x hx => mul_pos ha hx
      have hscaleTop :
          Tendsto (fun x : ℝ => |freq| * x)
            atTop atTop :=
        Filter.Tendsto.const_mul_atTop ha tendsto_id
      have hscale :
          Tendsto
            (fun p : ℝ × ℝ =>
              (|freq| * p.1, |freq| * p.2))
            ((𝓝[>] (0 : ℝ)) ×ˢ
              (atTop : Filter ℝ))
            ((𝓝[>] (0 : ℝ)) ×ˢ
              (atTop : Filter ℝ)) :=
        hscale0.prodMap hscaleTop
      have hscaled :
          Tendsto
            (fun p : ℝ × ℝ =>
              ∫ x in |freq| * p.1..|freq| * p.2,
                Real.sin x / x)
            ((𝓝[>] (0 : ℝ)) ×ˢ
              (atTop : Filter ℝ)) (𝓝 D) :=
        hlim.comp hscale
      exact Filter.Tendsto.congr
        (fun p =>
          (hilbertSine_frequency_change
            freq p.1 p.2).symm)
        (Filter.Tendsto.const_mul
          (Real.sign freq) hscaled)

/-- Conversion to the Mathlib Fourier frequency. -/
theorem hilbertSine_fourier_scale (ξ : ℝ) :
    Real.sign (2 * Real.pi * ξ) = Real.sign ξ ∧
      |2 * Real.pi * ξ| =
        2 * Real.pi * |ξ| := by
  have hp : 0 < 2 * Real.pi :=
    mul_pos (by norm_num) Real.pi_pos
  constructor
  · rcases lt_trichotomy ξ 0 with hn | rfl | hξ
    · rw [Real.sign_of_neg
        (mul_neg_of_pos_of_neg hp hn),
        Real.sign_of_neg hn]
    · simp
    · rw [Real.sign_of_pos (mul_pos hp hξ),
        Real.sign_of_pos hξ]
  · rw [abs_mul, abs_of_pos hp]

end Nuttall.DeficitI
