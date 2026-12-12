import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Connector

open Filter Set MeasureTheory
open scoped Topology Interval

noncomputable section

def point (u h : ℝ) : ℂ :=
  (u : ℂ) + (h : ℂ) * Complex.I

def kernel (k : ℕ) (w : ℂ) : ℂ :=
  w^k * Complex.exp (((1 / 3 : ℝ) : ℂ) * w^3)

def edge (k : ℕ) (a R h : ℝ) : ℂ :=
  ∫ u : ℝ in a..R, kernel k (point u h)

/-- Exact real part of the cubic exponent. -/
theorem phase_re (u h : ℝ) :
    (((1 / 3 : ℝ) : ℂ) * (point u h)^3).re =
      u^3 / 3 - u * h^2 := by
  simp [point, pow_succ,
    Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im] <;> ring

/-- Exact squared modulus of the connector point. -/
theorem point_norm_sq (u h : ℝ) :
    ‖point u h‖^2 = u^2 + h^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [point, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im] <;> ring

/-- A common bound for k = 0 and k = 1,
on either connector. -/
theorem connector_kernel_bound
    (k : ℕ) (hk : k ≤ 1)
    (a R h u : ℝ)
    (ha : 0 < a)
    (hau : a ≤ u)
    (huR : u ≤ R)
    (hh : h^2 = 3 * R^2) :
    ‖kernel k (point u h)‖ ≤
      (1 + 2 * R) * Real.exp (-(2 * a) * R^2) := by

  have hu : 0 ≤ u := ha.le.trans hau
  have hR : 0 ≤ R := hu.trans huR

  have hu2 : u^2 ≤ R^2 :=
    pow_le_pow_left₀ hu huR 2

  have hcub : u^3 ≤ u * R^2 := calc
    u^3 = u * u^2 := by ring
    _ ≤ u * R^2 :=
      mul_le_mul_of_nonneg_left hu2 hu

  have haux : a * R^2 ≤ u * R^2 :=
    mul_le_mul_of_nonneg_right hau (sq_nonneg R)

  have hnonneg : 0 ≤ u * R^2 :=
    mul_nonneg hu (sq_nonneg R)

  have hphase :
      (((1 / 3 : ℝ) : ℂ) *
        (point u h)^3).re ≤ -(2 * a) * R^2 := by
    rw [phase_re, hh]
    nlinarith only [hcub, haux, hnonneg]

  have hn : ‖point u h‖ ≤ 2 * R := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (show 0 ≤ 2 * R by positivity)).mp
    rw [point_norm_sq, hh]
    nlinarith only [hu2]

  have hp : ‖point u h‖^k ≤ 1 + 2 * R := by
    interval_cases k
    · simp only [pow_zero]
      linarith only [hR]
    · simp only [pow_one]
      linarith only [hn]

  rw [kernel, norm_mul, norm_pow, Complex.norm_exp]

  exact mul_le_mul hp
    (Real.exp_le_exp.mpr hphase)
    (Real.exp_pos _).le
    (by positivity)

/-- The factor R-a is the actual connector length. -/
theorem connector_integral_bound
    (k : ℕ) (hk : k ≤ 1)
    (a R h : ℝ)
    (ha : 0 < a)
    (haR : a ≤ R)
    (hh : h^2 = 3 * R^2) :
    ‖edge k a R h‖ ≤
      (1 + 2 * R) * Real.exp (-(2 * a) * R^2) *
        (R - a) := by

  have H :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := R)
      (f := fun u : ℝ => kernel k (point u h))
      (C := (1 + 2 * R) *
        Real.exp (-(2 * a) * R^2))
      (fun u hu => by
        rw [Set.uIoc_of_le haR] at hu
        exact connector_kernel_bound
          k hk a R h u ha hu.1.le hu.2 hh)

  simpa only [
    edge, abs_of_nonneg (sub_nonneg.mpr haR)
  ] using H

/-- Polynomial times Gaussian tends to zero.
Only an existing real exponential limit is used. -/
private theorem connector_decay
    (a : ℝ) (ha : 0 < a) :
    Tendsto
      (fun R : ℝ =>
        3 * R^2 * Real.exp (-(2 * a) * R^2))
      atTop (𝓝 0) := by

  have hq :
      Tendsto (fun R : ℝ => (2 * a) * R^2)
        atTop atTop :=
    (tendsto_pow_atTop
      (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop
        (by positivity)

  have ht :
      Tendsto
        (fun R : ℝ => ((2 * a) * R^2) *
          Real.exp (-((2 * a) * R^2)))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
        1).comp hq

  have hscale (R : ℝ) :
      (3 / (2 * a)) *
        (((2 * a) * R^2) *
          Real.exp (-((2 * a) * R^2))) =
        3 * R^2 * Real.exp (-(2 * a) * R^2) := by
    rw [← mul_assoc]
    have hc :
        (3 / (2 * a)) * ((2 * a) * R^2) =
          3 * R^2 := by
      field_simp [ha.ne'] <;> ring
    rw [hc, neg_mul]

  simpa only [hscale, mul_zero] using
    ht.const_mul (3 / (2 * a))

/-- The connector vanishes for every choice
of height satisfying the squared-height identity. -/
theorem connector_tendsto_zero
    (k : ℕ) (hk : k ≤ 1)
    (a : ℝ) (ha : 0 < a)
    (height : ℝ → ℝ)
    (hh : ∀ R : ℝ, (height R)^2 = 3 * R^2) :
    Tendsto (fun R : ℝ => edge k a R (height R))
      atTop (𝓝 0) := by

  refine squeeze_zero_norm' ?_ (connector_decay a ha)

  filter_upwards [
    eventually_ge_atTop (max a 1)
  ] with R hR

  have haR : a ≤ R :=
    (le_max_left a 1).trans hR

  have hR1 : 1 ≤ R :=
    (le_max_right a 1).trans hR

  have hR0 : 0 ≤ R := by linarith

  have hlin : 1 + 2 * R ≤ 3 * R := by
    linarith only [hR1]

  have hpoly :
      (1 + 2 * R) * (R - a) ≤ 3 * R^2 := calc
    _ ≤ (1 + 2 * R) * R :=
      mul_le_mul_of_nonneg_left
        (by linarith only [ha]) (by positivity)
    _ ≤ (3 * R) * R :=
      mul_le_mul_of_nonneg_right hlin hR0
    _ = _ := by ring

  calc
    ‖edge k a R (height R)‖ ≤
        (1 + 2 * R) *
          Real.exp (-(2 * a) * R^2) * (R - a) :=
      connector_integral_bound
        k hk a R (height R) ha haR (hh R)

    _ = ((1 + 2 * R) * (R - a)) *
          Real.exp (-(2 * a) * R^2) := by ring

    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        hpoly (Real.exp_pos _).le

/-- Both physical connectors, with sign = 1 or -1. -/
theorem ray_connector_tendsto_zero
    (k : ℕ) (hk : k ≤ 1)
    (a : ℝ) (ha : 0 < a)
    (sgn : ℝ) (hs : sgn^2 = 1) :
    Tendsto
      (fun R : ℝ =>
        edge k a R (sgn * Real.sqrt 3 * R))
      atTop (𝓝 0) := by

  apply connector_tendsto_zero k hk a ha
  intro R

  calc
    (sgn * Real.sqrt 3 * R)^2 =
        sgn^2 * (Real.sqrt 3)^2 * R^2 := by ring
    _ = _ := by
      rw [hs, Real.sq_sqrt
        (show (0 : ℝ) ≤ 3 by norm_num)]
      ring

end

end Nuttall.DeficitI.Airy.Connector

