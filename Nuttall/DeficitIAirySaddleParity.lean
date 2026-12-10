import Nuttall.DeficitIAirySaddle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

open MeasureTheory

noncomputable section

def cubicAngle (t : ℝ) : ℝ := t^3 / 3

def gaussianDensity (s : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ)^k * saddleGaussian s t

def cosDensity (s : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  gaussianDensity s k t *
    Complex.ofReal (Real.cos (cubicAngle t))

def sinDensity (s : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  gaussianDensity s k t *
    Complex.ofReal (Real.sin (cubicAngle t))

def saddleGaussianIntegral (s : ℂ) : ℂ :=
  ∫ t : ℝ, saddleGaussian s t

def saddleR0Density (s : ℂ) (t : ℝ) : ℂ :=
  cosDensity s 0 t - saddleGaussian s t

def saddleR0 (s : ℂ) : ℂ :=
  ∫ t : ℝ, saddleR0Density s t

def saddleR1 (s : ℂ) : ℂ :=
  s * saddleR0 s +
    (∫ t : ℝ, sinDensity s 1 t)

/-- Exact parity of the Gaussian and cubic angle. -/
theorem saddleGaussian_even (s : ℂ) (t : ℝ) :
    saddleGaussian s (-t) = saddleGaussian s t := by
  simp only [saddleGaussian, Complex.ofReal_neg, neg_sq]

theorem cubicAngle_neg (t : ℝ) :
    cubicAngle (-t) = -cubicAngle t := by
  unfold cubicAngle
  ring

/-- The oscillatory factor has the negative sine sign. -/
theorem saddleCubic_cos_sin (t : ℝ) :
    saddleCubic t =
      Complex.ofReal (Real.cos (cubicAngle t)) -
        Complex.I *
          Complex.ofReal (Real.sin (cubicAngle t)) := by

  have harg :
      -(Complex.I * (t : ℂ)^3 / 3) =
        Complex.ofReal (-cubicAngle t) *
          Complex.I := by
    simp only [cubicAngle, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat] <;> ring

  rw [saddleCubic, harg, Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg] <;> ring

theorem saddleKernel_split (s : ℂ) :
    saddleKernel s =
      fun t : ℝ =>
        cosDensity s 0 t -
          Complex.I * sinDensity s 0 t := by
  funext t
  rw [saddleKernel, saddleCubic_cos_sin]
  simp only [cosDensity, sinDensity, gaussianDensity,
    pow_zero, one_mul] <;> ring

/-- A common bounded multiplier lemma. -/
private theorem bounded_real_mul_integrable
    (f : ℝ → ℂ) (hf : Integrable f)
    (g : ℝ → ℝ) (hg : Continuous g)
    (hb : ∀ t, abs (g t) ≤ 1) :
    Integrable (fun t : ℝ =>
      f t * Complex.ofReal (g t)) := by

  have hm :
      AEStronglyMeasurable
        (fun t : ℝ => Complex.ofReal (g t))
        volume :=
    (Complex.continuous_ofReal.comp hg).aestronglyMeasurable

  refine hf.norm.mono'
    (hf.aestronglyMeasurable.mul hm) ?_

  filter_upwards with t

  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

  exact mul_le_of_le_one_right
    (norm_nonneg _) (hb t)

/-- Existing complex Gaussian integrability
for the two required polynomial weights. -/
theorem gaussianDensity_integrable
    (s : ℂ) (ha : 0 < s.re)
    (k : ℕ) (hk : k ≤ 1) :
    Integrable (gaussianDensity s k) := by

  interval_cases k

  · have hh : gaussianDensity s 0 = (fun t : ℝ => Complex.exp (-s * (t : ℂ)^2)) := by
      funext t
      simp [gaussianDensity, saddleGaussian]
    rw [hh]
    exact integrable_cexp_neg_mul_sq ha
  · have hh : gaussianDensity s 1 = (fun t : ℝ => (t : ℂ) * Complex.exp (-s * (t : ℂ)^2)) := by
      funext t
      simp [gaussianDensity, saddleGaussian]
    rw [hh]
    exact integrable_mul_cexp_neg_mul_sq ha


theorem cosDensity_integrable
    (s : ℂ) (ha : 0 < s.re)
    (k : ℕ) (hk : k ≤ 1) :
    Integrable (cosDensity s k) := by

  exact bounded_real_mul_integrable
    (gaussianDensity s k)
    (gaussianDensity_integrable s ha k hk)
    (fun t => Real.cos (cubicAngle t))
    (by unfold cubicAngle; fun_prop)
    (fun t => Real.abs_cos_le_one (cubicAngle t))

theorem sinDensity_integrable
    (s : ℂ) (ha : 0 < s.re)
    (k : ℕ) (hk : k ≤ 1) :
    Integrable (sinDensity s k) := by

  exact bounded_real_mul_integrable
    (gaussianDensity s k)
    (gaussianDensity_integrable s ha k hk)
    (fun t => Real.sin (cubicAngle t))
    (by unfold cubicAngle; fun_prop)
    (fun t => Real.abs_sin_le_one (cubicAngle t))

theorem saddleKernel_integrable
    (s : ℂ) (ha : 0 < s.re) :
    Integrable (saddleKernel s) := by

  rw [saddleKernel_split]

  exact
    (cosDensity_integrable s ha 0 (by decide)).sub'
      ((sinDensity_integrable s ha 0
        (by decide)).const_mul Complex.I)

/-- Reflection of an odd complex-valued function.
No positivity of the integrand is assumed. -/
private theorem integral_odd_zero
    (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, f (-t) = -f t) :
    (∫ t : ℝ, f t) = 0 := by

  have H :=
    integral_neg_eq_self f (volume : Measure ℝ)

  simp only [hf, integral_neg] at H

  linear_combination -(1 / 2 : ℂ) * H

/-- Gaussian times sine is odd. -/
theorem sinDensity_zero_odd (s : ℂ) (t : ℝ) :
    sinDensity s 0 (-t) = -sinDensity s 0 t := by

  simp only [sinDensity, gaussianDensity,
    pow_zero, one_mul, saddleGaussian_even,
    cubicAngle_neg, Real.sin_neg,
    Complex.ofReal_neg, mul_neg]

/-- t times Gaussian times cosine is odd. -/
theorem cosDensity_one_odd (s : ℂ) (t : ℝ) :
    cosDensity s 1 (-t) = -cosDensity s 1 t := by

  simp only [cosDensity, gaussianDensity,
    pow_one, saddleGaussian_even, cubicAngle_neg,
    Real.cos_neg, Complex.ofReal_neg, neg_mul]

theorem saddle_sin_integral_zero (s : ℂ) :
    (∫ t : ℝ, sinDensity s 0 t) = 0 :=
  integral_odd_zero
    (sinDensity s 0) (sinDensity_zero_odd s)

theorem saddle_tcos_integral_zero (s : ℂ) :
    (∫ t : ℝ, cosDensity s 1 t) = 0 :=
  integral_odd_zero
    (cosDensity s 1) (cosDensity_one_odd s)

/-- Signed cosine remainder, not its absolute value. -/
theorem saddleR0Density_factor (s : ℂ) (t : ℝ) :
    saddleR0Density s t =
      saddleGaussian s t *
        Complex.ofReal
          (Real.cos (cubicAngle t) - 1) := by

  simp only [saddleR0Density, cosDensity,
    gaussianDensity, pow_zero, one_mul,
    Complex.ofReal_sub, Complex.ofReal_one] <;> ring

theorem saddleR0Density_integrable
    (s : ℂ) (ha : 0 < s.re) :
    Integrable (saddleR0Density s) :=

  (cosDensity_integrable s ha 0 (by decide)).sub'
    (integrable_cexp_neg_mul_sq (b := s) ha)

/-- Integrability of the signed first-moment remainder. -/
theorem saddleR1Density_integrable
    (s : ℂ) (ha : 0 < s.re) :
    Integrable (fun t : ℝ =>
      s * saddleR0Density s t +
        sinDensity s 1 t) :=
  ((saddleR0Density_integrable s ha).const_mul s).add
    (sinDensity_integrable s ha 1 (by decide))

/-- Exact zeroth-moment decomposition. -/
theorem saddle_zero_moment_decomposition
    (s : ℂ) (ha : 0 < s.re) :
    (∫ t : ℝ, saddleKernel s t) =
      saddleGaussianIntegral s + saddleR0 s := by

  have hC := cosDensity_integrable s ha 0 (by decide)
  have hS := sinDensity_integrable s ha 0 (by decide)
  have hG := integrable_cexp_neg_mul_sq (b := s) ha

  have hR :
      saddleR0 s =
        (∫ t : ℝ, cosDensity s 0 t) -
          saddleGaussianIntegral s := by

    unfold saddleR0 saddleR0Density
      saddleGaussianIntegral
    exact integral_sub hC hG

  rw [saddleKernel_split,
    integral_sub hC (hS.const_mul Complex.I),
    integral_const_mul,
    saddle_sin_integral_zero,
    mul_zero, sub_zero, hR]

  ring

/-- Exact pointwise splitting of the first moment.
The t*sin term has the positive sign. -/
theorem saddle_first_kernel_split (s : ℂ) :
    (fun t : ℝ =>
      saddlePoint s t * saddleKernel s t) =
    fun t : ℝ =>
      s * saddleKernel s t +
        (Complex.I * cosDensity s 1 t +
          sinDensity s 1 t) := by

  funext t

  have hK := congrFun (saddleKernel_split s) t

  calc
    _ = s * saddleKernel s t +
          (Complex.I *
              ((t : ℂ) * cosDensity s 0 t) -
            Complex.I^2 *
              ((t : ℂ) * sinDensity s 0 t)) := by
        simp only [saddlePoint, hK]
        ring

    _ = _ := by
        rw [Complex.I_sq]
        simp only [cosDensity, sinDensity,
          gaussianDensity, pow_zero, pow_one,
          one_mul] <;> ring

theorem saddle_first_kernel_integrable
    (s : ℂ) (ha : 0 < s.re) :
    Integrable (fun t : ℝ =>
      saddlePoint s t * saddleKernel s t) := by

  rw [saddle_first_kernel_split]

  exact
    ((saddleKernel_integrable s ha).const_mul s).add
      (((cosDensity_integrable s ha 1
        (by decide)).const_mul Complex.I).add
          (sinDensity_integrable s ha 1 (by decide)))

/-- Exact first-moment decomposition. -/
theorem saddle_first_moment_decomposition
    (s : ℂ) (ha : 0 < s.re) :
    (∫ t : ℝ, saddlePoint s t * saddleKernel s t) =
      s * saddleGaussianIntegral s + saddleR1 s := by

  have hK := saddleKernel_integrable s ha
  have hC := cosDensity_integrable s ha 1 (by decide)
  have hS := sinDensity_integrable s ha 1 (by decide)

  have h1 := integral_add (hK.const_mul s) ((hC.const_mul Complex.I).add hS)
  have h2 := integral_add (hC.const_mul Complex.I) hS
  simp only [Pi.add_apply] at h1 h2
  rw [saddle_first_kernel_split, h1, h2]

  simp only [
    integral_const_mul,
    saddle_tcos_integral_zero,
    mul_zero, zero_add,
    saddle_zero_moment_decomposition s ha,
    saddleR1
  ] <;> ring

/-- The real moments needed for the remainder bounds,
including degrees 4 and 6. -/
theorem saddle_real_moment_integrable
    (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Integrable (fun t : ℝ =>
      t^n * Real.exp (-a*t^2)) := by

  have hn : (-1 : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le
      (by norm_num : (-1 : ℝ) < 0)
      (Nat.cast_nonneg n)

  simpa only [Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq
      ha (s := (n : ℝ)) hn)

/-- Physical Ai with its exact signed remainder. -/
theorem AiVertical_saddle_remainder
    (z s : ℂ) (hs : s^2 = z)
    (ha : 0 < s.re) :
    AiVertical z =
      ((1 / (2 * (Real.pi : ℂ))) *
        saddlePrefactor s) *
        (saddleGaussianIntegral s + saddleR0 s) := by

  rw [AiVertical_saddle z s hs ha,
    saddle_zero_moment_decomposition s ha]

/-- Physical derivative with its exact signed remainder. -/
theorem AiVertical_deriv_saddle_remainder
    (z s : ℂ) (hs : s^2 = z)
    (ha : 0 < s.re) :
    deriv AiVertical z =
      (-(1 / (2 * (Real.pi : ℂ))) *
        saddlePrefactor s) *
        (s * saddleGaussianIntegral s + saddleR1 s) := by

  rw [AiVertical_deriv_saddle z s hs ha,
    saddle_first_moment_decomposition s ha]

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.saddle_sin_integral_zero
#print axioms Nuttall.DeficitI.Airy.Saddle.saddle_tcos_integral_zero
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleR0Density_integrable
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleR1Density_integrable
#print axioms Nuttall.DeficitI.Airy.Saddle.saddle_real_moment_integrable
#print axioms Nuttall.DeficitI.Airy.Saddle.AiVertical_saddle_remainder
#print axioms Nuttall.DeficitI.Airy.Saddle.AiVertical_deriv_saddle_remainder
