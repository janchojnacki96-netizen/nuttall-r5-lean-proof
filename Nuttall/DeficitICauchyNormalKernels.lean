module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set FourierTransform
open scoped FourierTransform ENNReal

/-- Half of the usual Poisson kernel. -/
def cauchyNormalPoisson (h x : ℝ) : ℝ :=
  h / (2 * Real.pi * (x ^ 2 + h ^ 2))

/-- The odd part, including the Cauchy normalization. -/
def cauchyNormalOdd (h x : ℝ) : ℂ :=
  ((x / (2 * Real.pi * (x ^ 2 + h ^ 2)) : ℝ) : ℂ) *
    Complex.I

theorem cauchyNormalPoisson_nonneg
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 ≤ cauchyNormalPoisson h x := by
  unfold cauchyNormalPoisson
  positivity

theorem cauchyNormalPoisson_even (h x : ℝ) :
    cauchyNormalPoisson h (-x) =
      cauchyNormalPoisson h x := by
  simp [cauchyNormalPoisson, neg_sq]

theorem cauchyNormalOdd_odd (h x : ℝ) :
    cauchyNormalOdd h (-x) =
      -cauchyNormalOdd h x := by
  simp [cauchyNormalOdd, neg_sq, neg_div, neg_mul]

/-- Exact half mass, using the existing arctangent integral. -/
theorem cauchyNormalPoisson_mass
    {h : ℝ} (hh : 0 < h) :
    Integrable (cauchyNormalPoisson h) volume ∧
      (∫ x : ℝ, cauchyNormalPoisson h x) = 1 / 2 := by
  have hscale :
      cauchyNormalPoisson h =
        fun x : ℝ =>
          (1 / (2 * Real.pi * h)) *
            (1 + (h⁻¹ * x) ^ 2)⁻¹ := by
    funext x
    unfold cauchyNormalPoisson
    have h₁ : (1 + (h⁻¹ * x) ^ 2) ≠ 0 := by
      positivity
    have h₂ : (x ^ 2 + h ^ 2) ≠ 0 := by
      positivity
    field_simp [hh.ne', Real.pi_ne_zero, h₁, h₂] <;> ring
  rw [hscale]
  have hi :
      Integrable (fun x : ℝ =>
        (1 + (h⁻¹ * x) ^ 2)⁻¹) volume :=
    (integrable_comp_mul_left_iff
      (fun x : ℝ => (1 + x ^ 2)⁻¹)
      (inv_ne_zero hh.ne')).2
        integrable_inv_one_add_sq
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul,
    Measure.integral_comp_mul_left
      (fun x : ℝ => (1 + x ^ 2)⁻¹) h⁻¹,
    inv_inv, abs_of_pos hh, smul_eq_mul,
    integral_univ_inv_one_add_sq]
  field_simp [Real.pi_ne_zero, hh.ne'] <;> ring

/-- Exact physical decomposition.
x = s-t; τ is the signed normal side.
σ is the independent orientation factor. -/
theorem cauchyNormal_kernel_split
    {h : ℝ} (hh : 0 < h)
    (σ : ℂ) (τ x : ℝ)
    (hτ : τ = 1 ∨ τ = -1) :
    (σ / (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) *
      (-(x : ℂ) -
        (↑(τ * h) : ℂ) * Complex.I)⁻¹ =
      σ * (cauchyNormalOdd h x +
        (τ : ℂ) * (cauchyNormalPoisson h x : ℂ)) := by
  have ht : τ ^ 2 = 1 := by
    rcases hτ with rfl | rfl <;> norm_num
  have hd : 0 < x ^ 2 + h ^ 2 := by
    positivity
  let c : ℂ :=
    ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  let z : ℂ :=
    -(x : ℂ) - (↑(τ * h) : ℂ) * Complex.I
  have hcR : c.re = 0 := by simp [c]
  have hcI : c.im = 2 * Real.pi := by simp [c]
  have hzR : z.re = -x := by simp [z]
  have hzI : z.im = -(τ * h) := by simp [z]
  have hcS : Complex.normSq c =
      (2 * Real.pi) ^ 2 := by
    rw [Complex.normSq_apply, hcR, hcI]
    ring
  have hzS : Complex.normSq z =
      x ^ 2 + h ^ 2 := by
    rw [Complex.normSq_apply, hzR, hzI]
    calc
      _ = x ^ 2 + τ ^ 2 * h ^ 2 := by ring
      _ = _ := by rw [ht, one_mul]
  change σ / c * z⁻¹ = _
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  apply Complex.ext <;>
    simp only [cauchyNormalOdd, cauchyNormalPoisson,
      Complex.mul_re, Complex.mul_im,
      Complex.inv_re, Complex.inv_im,
      hcR, hcI, hzR, hzI, hcS, hzS,
      Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] <;>
    field_simp [Real.pi_ne_zero, hd.ne'] <;> ring

/-- Positive-frequency exponential symbol.
The value at zero is irrelevant in L². -/
@[expose] def cauchyNormalHalfSymbol (h : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator
    (fun ξ : ℝ =>
      Complex.exp
        ((↑(-(2 * Real.pi * h)) : ℂ) * (ξ : ℂ)))

theorem cauchyNormalHalfSymbol_integrable
    {h : ℝ} (hh : 0 < h) :
    Integrable (cauchyNormalHalfSymbol h) volume := by
  have hp : 0 < 2 * Real.pi * h := by positivity
  unfold cauchyNormalHalfSymbol
  apply (integrable_indicator_iff measurableSet_Ioi).2
  exact integrableOn_exp_mul_complex_Ioi
    (a := (↑(-(2 * Real.pi * h)) : ℂ))
    (by simpa using neg_lt_zero.mpr hp) 0

theorem cauchyNormalHalfSymbol_norm_le_one
    {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    ‖cauchyNormalHalfSymbol h ξ‖ ≤ 1 := by
  have hp : 0 < 2 * Real.pi * h := by positivity
  by_cases hξ : ξ ∈ Ioi (0 : ℝ)
  · rw [cauchyNormalHalfSymbol,
      Set.indicator_of_mem hξ, Complex.norm_exp]
    have hre :
        ((↑(-(2 * Real.pi * h)) : ℂ) *
          (ξ : ℂ)).re =
            -(2 * Real.pi * h) * ξ := by
      simp [Complex.mul_re]
    rw [hre]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hp.le)
        (mem_Ioi.mp hξ).le)
  · simp [cauchyNormalHalfSymbol, hξ]

theorem cauchyNormalHalfSymbol_memLp_two
    {h : ℝ} (hh : 0 < h) :
    MemLp (cauchyNormalHalfSymbol h) 2 volume := by
  have hi := cauchyNormalHalfSymbol_integrable hh
  apply (memLp_two_iff_integrable_sq_norm
    hi.aestronglyMeasurable).2
  refine hi.norm.mono'
    (hi.aestronglyMeasurable.norm.pow 2) ?_
  refine ae_of_all _ (fun ξ => ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), pow_two]
  exact
    (mul_le_mul_of_nonneg_right
      (cauchyNormalHalfSymbol_norm_le_one hh ξ)
      (norm_nonneg _)).trans_eq (one_mul _)

/-- Exact inverse Fourier integral on the positive half-line.
No Plemelj formula and no principal value. -/
theorem cauchyNormalHalfSymbol_fourierInv
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    𝓕⁻ (cauchyNormalHalfSymbol h) x =
      (cauchyNormalPoisson h x : ℂ) +
        cauchyNormalOdd h x := by
  have hp : 0 < 2 * Real.pi * h := by positivity
  have hd : 0 < x ^ 2 + h ^ 2 := by positivity
  let z : ℂ :=
    (↑(-(2 * Real.pi * h)) : ℂ) +
      (↑(2 * Real.pi * x) : ℂ) * Complex.I
  have hre : z.re = -(2 * Real.pi * h) := by
    simp [z]
  have him : z.im = 2 * Real.pi * x := by
    simp [z]
  have hz : z.re < 0 := by
    rw [hre]
    exact neg_lt_zero.mpr hp
  have hnorm : Complex.normSq z =
      (2 * Real.pi) ^ 2 * (x ^ 2 + h ^ 2) := by
    rw [Complex.normSq_apply, hre, him]
    ring
  rw [Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ ξ in Ioi (0 : ℝ),
          Complex.exp (z * (ξ : ℂ)) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      refine ae_of_all _ (fun ξ => ?_)
      by_cases hξ : ξ ∈ Ioi (0 : ℝ)
      · simp only [cauchyNormalHalfSymbol,
          Set.indicator_of_mem hξ,
          smul_eq_mul, ← Complex.exp_add]
        congr 1
        simp only [z, Complex.ofReal_mul,
          Complex.ofReal_neg]
        ring
      · simp [cauchyNormalHalfSymbol, hξ]
    _ = -1 / z := by
      rw [integral_exp_mul_complex_Ioi hz]
      simp
    _ = _ := by
      apply Complex.ext
      · rw [Complex.div_re, hre, him, hnorm]
        simp only [Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
        simp only [cauchyNormalPoisson, cauchyNormalOdd, Complex.add_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, sub_zero, zero_mul, add_zero, zero_sub] <;>
          field_simp [Real.pi_ne_zero, hd.ne'] <;> ring
      · rw [Complex.div_im, hre, him, hnorm]
        simp only [Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
        simp only [cauchyNormalPoisson, cauchyNormalOdd, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_mul, add_zero, zero_add] <;>
          field_simp [Real.pi_ne_zero, hd.ne'] <;> ring

/-- Reflection gives the negative-frequency half-line,
with the opposite odd part. -/
theorem cauchyNormalHalfSymbol_reflect_fourierInv
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ =>
      cauchyNormalHalfSymbol h (-ξ)) x =
      (cauchyNormalPoisson h x : ℂ) -
        cauchyNormalOdd h x := by
  change 𝓕⁻
    (cauchyNormalHalfSymbol h ∘
      (LinearIsometryEquiv.neg ℝ :
        ℝ ≃ₗᵢ[ℝ] ℝ)) x = _
  rw [Real.fourierInv_comp_linearIsometry]
  change 𝓕⁻ (cauchyNormalHalfSymbol h) (-x) = _
  rw [cauchyNormalHalfSymbol_fourierInv hh,
    cauchyNormalPoisson_even,
    cauchyNormalOdd_odd, sub_eq_add_neg]

end Nuttall.DeficitI

