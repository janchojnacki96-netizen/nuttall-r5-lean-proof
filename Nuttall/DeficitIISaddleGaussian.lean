import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Nuttall.DeficitII

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

def c12Gaussian (b : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (-b * (s : ℂ) ^ 2)

def c12Half (z : ℂ) : ℂ :=
  z ^ (1 / 2 : ℂ)

def c12Normalizer : ℂ :=
  (((2 * Real.pi * Real.sqrt 2 : ℝ) : ℂ))⁻¹

theorem c12_half_sq (z : ℂ) :
    (c12Half z) ^ 2 = z := by
  unfold c12Half
  rw [one_div]
  exact Complex.cpow_ofNat_inv_pow z 2

/-- Principal square root in the right half-plane
has strictly positive real part. -/
theorem c12_half_re_pos
    (z : ℂ)
    (hz : 0 < z.re) :
    0 < (c12Half z).re := by
  have hn : z ≠ 0 := by
    intro he
    simp [he] at hz

  have ha :
      |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl hz)

  have hi :
      (Complex.log z * (1 / 2 : ℂ)).im =
        z.arg / 2 := by
    rw [show (1 / 2 : ℂ) =
        ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.im_mul_ofReal,
      Complex.log_im]
    ring

  unfold c12Half
  rw [Complex.cpow_def_of_ne_zero hn,
    Complex.exp_re, hi]

  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  rcases abs_lt.mp ha with ⟨hl, hu⟩
  exact ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩

/-- Two square roots with positive real part
and the same square coincide. -/
theorem c12_positive_square_unique
    (u v : ℂ)
    (hu : 0 < u.re)
    (hv : 0 < v.re)
    (h : u ^ 2 = v ^ 2) :
    u = v := by
  have he : (u - v) * (u + v) = 0 := by
    calc
      _ = u ^ 2 - v ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp he with h₁ | h₂
  · exact sub_eq_zero.mp h₁
  · have H := congrArg Complex.re h₂
    simp only [Complex.add_re,
      Complex.zero_re] at H
    linarith

/-- Exact normalization of the complex Gaussian.
In particular, no unidentified square-root sign remains. -/
theorem c12_gaussian_normalized
    (b : ℂ)
    (hb : 0 < b.re) :
    c12Normalizer *
      (∫ s : ℝ, c12Gaussian b s) =
      (c12Half
        ((8 : ℂ) * (Real.pi : ℂ) * b))⁻¹ := by

  have hbne : b ≠ 0 := by
    intro he
    simp [he] at hb

  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero

  let d : ℝ := 2 * Real.pi * Real.sqrt 2
  let G : ℂ := c12Half ((Real.pi : ℂ) / b)
  let R : ℂ :=
    c12Half ((8 : ℂ) * (Real.pi : ℂ) * b)

  have hd : 0 < d := by
    dsimp [d]
    positivity

  have hGbase :
      0 < ((Real.pi : ℂ) / b).re := by
    rw [Complex.div_re]
    simp only [Complex.ofReal_re,
      Complex.ofReal_im, zero_mul,
      zero_div, add_zero]
    exact div_pos
      (mul_pos Real.pi_pos hb)
      (Complex.normSq_pos.mpr hbne)

  have hRbase :
      0 < ((8 : ℂ) *
        (Real.pi : ℂ) * b).re := by
    rw [show (8 : ℂ) * (Real.pi : ℂ) =
        ((8 * Real.pi : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul]
    positivity

  have hGpos : 0 < G.re :=
    c12_half_re_pos _ hGbase

  have hRpos : 0 < R.re :=
    c12_half_re_pos _ hRbase

  have hRne : R ≠ 0 := by
    intro he
    simp [he] at hRpos

  have hGsq :
      G ^ 2 = (Real.pi : ℂ) / b :=
    c12_half_sq _

  have hRsq :
      R ^ 2 =
        (8 : ℂ) * (Real.pi : ℂ) * b :=
    c12_half_sq _

  have hd2r :
      d ^ 2 = 8 * Real.pi ^ 2 := by
    simp only [d, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring

  have hd2 :
      (d : ℂ) ^ 2 =
        8 * (Real.pi : ℂ) ^ 2 := by
    exact_mod_cast hd2r

  have hleft :
      0 < (G / (d : ℂ)).re := by
    rw [div_eq_mul_inv,
      ← Complex.ofReal_inv,
      Complex.re_mul_ofReal]
    exact mul_pos hGpos (inv_pos.mpr hd)

  have hright : 0 < (R⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hRpos
      (Complex.normSq_pos.mpr hRne)

  have hsq :
      (G / (d : ℂ)) ^ 2 =
        (R⁻¹) ^ 2 := by
    rw [div_pow, inv_pow,
      hGsq, hRsq, hd2]
    field_simp [hbne, hpi] <;> ring

  have he :=
    c12_positive_square_unique
      (G / (d : ℂ)) R⁻¹
      hleft hright hsq

  have hgauss :
      (∫ s : ℝ, c12Gaussian b s) = G := by
    exact integral_gaussian_complex hb

  rw [hgauss]
  change (d : ℂ)⁻¹ * G = R⁻¹
  calc
    _ = G / (d : ℂ) := by
      rw [div_eq_mul_inv, mul_comm]
    _ = _ := he

theorem c12_gaussian_integrable
    (b : ℂ)
    (hb : 0 < b.re) :
    Integrable (c12Gaussian b) :=
  integrable_cexp_neg_mul_sq hb

theorem c12_gaussian_norm
    (b : ℂ) (s : ℝ) :
    ‖c12Gaussian b s‖ =
      Real.exp (-b.re * s ^ 2) :=
  norm_cexp_neg_mul_sq b s

/-- Exact real integral of the modulus of the
complex Gaussian, used only in error estimates. -/
theorem c12_gaussian_norm_integral
    (b : ℂ) :
    (∫ s : ℝ, ‖c12Gaussian b s‖) =
      Real.sqrt (Real.pi / b.re) := by
  simp_rw [c12_gaussian_norm]
  exact integral_gaussian b.re

end

end Nuttall.DeficitII
