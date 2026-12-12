import Nuttall.DeficitIIVerticalScalarBudget
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set MeasureTheory
open scoped Interval

noncomputable section

/-- Complex denominator of the literal B5 kernel. -/
private def d11Den (u h b s : ℝ) : ℂ :=
  ((u - h * s ^ 2 : ℝ) : ℂ) +
    ((b * s : ℝ) : ℂ) * Complex.I

private theorem d11Den_re (u h b s : ℝ) :
    (d11Den u h b s).re = u - h * s ^ 2 := by
  simp [d11Den, Complex.mul_re, pow_two]

private theorem d11Den_im (u h b s : ℝ) :
    (d11Den u h b s).im = b * s := by
  simp [d11Den, Complex.mul_im, pow_two]

private theorem d11Kernel_eq_inv_re
    (u h b s : ℝ) :
    verticalKernel u h b s =
      ((d11Den u h b s)⁻¹).re := by
  simp only [Complex.inv_re,
    Complex.normSq_apply, d11Den_re, d11Den_im,
    verticalKernel, verticalDenSq, pow_two]
  ring_nf

/-- Uniform perturbation estimate on the entire
closed interval [0,1].

No positivity assumption on u-h is required. -/
theorem tempoSaddle_verticalKernel_stability
    {u h b δ s : ℝ}
    (hδ : 0 ≤ δ)
    (hsmall : δ ≤ 1 / 6)
    (hu : |u - 1| ≤ δ)
    (hh : |h - 1| ≤ δ)
    (hb : |b - 2| ≤ δ)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    |verticalKernel u h b s -
      verticalKernel 1 1 2 s| ≤ 6 * δ := by

  let v := d11Den u h b s
  let v0 := d11Den 1 1 2 s

  have hvre : v.re = u - h * s ^ 2 :=
    d11Den_re u h b s

  have hvim : v.im = b * s :=
    d11Den_im u h b s

  have hv0re : v0.re = 1 - s ^ 2 := by
    simp [v0, d11Den_re]

  have hv0im : v0.im = 2 * s :=
    d11Den_im 1 1 2 s

  have hs2 : s ^ 2 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ hs.1 hs.2 2

  -- The limiting denominator has norm at least one.
  have h0sq :
      ‖v0‖ ^ 2 = (1 + s ^ 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply,
      hv0re, hv0im]
    ring

  have h0norm : 1 ≤ ‖v0‖ := by
    apply (sq_le_sq₀
      (by norm_num : (0 : ℝ) ≤ 1)
      (norm_nonneg v0)).mp
    rw [h0sq]
    nlinarith only [sq_nonneg s, sq_nonneg (s ^ 2)]

  -- Real-part perturbation: at most 2δ.
  have hhs :
      |(h - 1) * s ^ 2| ≤ δ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    calc
      _ ≤ δ * 1 :=
        mul_le_mul hh hs2 (sq_nonneg _) hδ
      _ = δ := mul_one _

  have hre : |(v - v0).re| ≤ 2 * δ := by
    rw [Complex.sub_re, hvre, hv0re]
    rw [show
      u - h * s ^ 2 - (1 - s ^ 2) =
        (u - 1) + (-((h - 1) * s ^ 2)) by ring]
    calc
      _ ≤ |u - 1| + |-((h - 1) * s ^ 2)| :=
        abs_add_le _ _
      _ ≤ 2 * δ := by
        rw [abs_neg]
        linarith only [hu, hhs]

  -- Imaginary-part perturbation: at most δ.
  have him : |(v - v0).im| ≤ δ := by
    rw [Complex.sub_im, hvim, hv0im]
    rw [show b * s - 2 * s = (b - 2) * s by ring]
    rw [abs_mul, abs_of_nonneg hs.1]
    calc
      _ ≤ δ * 1 :=
        mul_le_mul hb hs.2 hs.1 hδ
      _ = δ := mul_one _

  have hdiff : ‖v - v0‖ ≤ 3 * δ := by
    calc
      _ ≤ |(v - v0).re| + |(v - v0).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by linarith only [hre, him]

  -- Uniform clearance of the perturbed denominator.
  have htriangle := norm_sub_le v (v - v0)
  rw [sub_sub_cancel] at htriangle

  have hvnorm : (1 / 2 : ℝ) ≤ ‖v‖ := by
    linarith only [htriangle, hdiff, h0norm, hsmall]

  have hvne : v ≠ 0 :=
    norm_pos_iff.mp
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hvnorm)

  have hv0ne : v0 ≠ 0 :=
    norm_pos_iff.mp
      ((by norm_num : (0 : ℝ) < 1).trans_le h0norm)

  have hprod : (1 / 2 : ℝ) ≤ ‖v‖ * ‖v0‖ := by
    calc
      (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := by ring
      _ ≤ _ :=
        mul_le_mul hvnorm h0norm
          (by norm_num) (norm_nonneg v)

  have hinv :
      v⁻¹ - v0⁻¹ = -(v - v0) / (v * v0) := by
    field_simp [hvne, hv0ne] <;> ring

  rw [d11Kernel_eq_inv_re u h b s,
      d11Kernel_eq_inv_re 1 1 2 s,
      ← Complex.sub_re]

  change |(v⁻¹ - v0⁻¹).re| ≤ 6 * δ

  calc
    _ ≤ ‖v⁻¹ - v0⁻¹‖ :=
      Complex.abs_re_le_norm _
    _ = ‖v - v0‖ / (‖v‖ * ‖v0‖) := by
      rw [hinv, Complex.norm_div, norm_neg,
        Complex.norm_mul]
    _ ≤ (3 * δ) / (‖v‖ * ‖v0‖) :=
      div_le_div_of_nonneg_right hdiff
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (3 * δ) / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) hδ)
        (by norm_num) hprod
    _ = 6 * δ := by ring

/-- Continuity of the actual rational kernel. -/
private theorem d11Kernel_continuous
    {u h b : ℝ}
    (hu : 0 < u)
    (hb : 0 < b) :
    Continuous (verticalKernel u h b) := by

  have hn :
      Continuous (fun s : ℝ => u - h * s ^ 2) := by
    fun_prop

  have hd :
      Continuous (fun s : ℝ =>
        verticalDenSq u h b s) := by
    unfold verticalDenSq
    fun_prop

  unfold verticalKernel
  exact hn.div hd
    (fun s =>
      (verticalDenSq_pos (s := s) hu hb).ne')

/-- Integration preserves the uniform constant,
because the integration interval has length one. -/
theorem tempoSaddle_verticalKernel_integral_stability
    {u h b δ : ℝ}
    (hδ : 0 ≤ δ)
    (hsmall : δ ≤ 1 / 6)
    (hu : |u - 1| ≤ δ)
    (hh : |h - 1| ≤ δ)
    (hb : |b - 2| ≤ δ) :
    |(∫ s in (0 : ℝ)..1, verticalKernel u h b s) -
      (∫ s in (0 : ℝ)..1, verticalKernel 1 1 2 s)|
      ≤ 6 * δ := by

  have hu0 : 0 < u := by
    linarith only [(abs_le.mp hu).1, hsmall]

  have hb0 : 0 < b := by
    linarith only [(abs_le.mp hb).1, hsmall]

  have hi :
      IntervalIntegrable
        (verticalKernel u h b) volume 0 1 :=
    (d11Kernel_continuous hu0 hb0).intervalIntegrable 0 1

  have hi0 :
      IntervalIntegrable
        (verticalKernel 1 1 2) volume 0 1 :=
    (d11Kernel_continuous
      (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 2)).intervalIntegrable 0 1

  rw [← intervalIntegral.integral_sub hi hi0]

  have hnorm :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1)
      (f := fun s =>
        verticalKernel u h b s -
          verticalKernel 1 1 2 s)
      (C := 6 * δ)
      (by
        intro s hs
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        rw [Real.norm_eq_abs]
        exact tempoSaddle_verticalKernel_stability
          hδ hsmall hu hh hb
          (Ioc_subset_Icc_self hs))

  simpa only [Real.norm_eq_abs, sub_zero,
    abs_one, mul_one] using hnorm

end

end Nuttall.DeficitII
