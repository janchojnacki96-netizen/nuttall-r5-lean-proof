module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set

@[expose] def hilbertAbelIntegral (a : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) * Real.sinc x

theorem hilbertAbelIntegral_def (a : ℝ) :
    hilbertAbelIntegral a =
      ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) * Real.sinc x := rfl

theorem hilbertAbel_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-a * x) * Real.sinc x)
      (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono'
    (by fun_prop) (Filter.Eventually.of_forall (fun x => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (Real.abs_sinc_le_one x) (Real.exp_pos _).le

/-- Laplace integral of cosine, by taking the real
part of the exponential. -/
theorem hilbertAbel_cos_integral {a : ℝ}
    (ha : 0 < a) (t : ℝ) :
    (∫ x in Ioi (0 : ℝ),
      Real.exp (-a * x) * Real.cos (t * x)) =
      a / (a ^ 2 + t ^ 2) := by
  let z : ℂ := -(a : ℂ) + (t : ℂ) * Complex.I
  have hz : z.re < 0 := by
    simpa [z] using neg_lt_zero.mpr ha
  have h := integral_exp_mul_complex_Ioi hz 0
  have hr :=
    integral_re (integrableOn_exp_mul_complex_Ioi hz 0)
  change
    (∫ x in Ioi (0 : ℝ),
      (Complex.exp (z * (x : ℂ))).re) =
    (∫ x in Ioi (0 : ℝ),
      Complex.exp (z * (x : ℂ))).re at hr
  rw [h] at hr
  have hre (x : ℝ) :
      (Complex.exp (z * (x : ℂ))).re =
        Real.exp (-a * x) * Real.cos (t * x) := by
    have he : z * (x : ℂ) =
        (↑(-a * x) : ℂ) +
          (↑(t * x) : ℂ) * Complex.I := by
      simp only [z, Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    rw [he, Complex.exp_re]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  calc
    _ = ∫ x in Ioi (0 : ℝ),
          (Complex.exp (z * (x : ℂ))).re := by
      simp_rw [hre]
    _ = (-Complex.exp (z * (0 : ℂ)) / z).re := hr
    _ = _ := by
      simp [z, Complex.div_re, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im, pow_two]

theorem hilbertAbel_sinc_cos (x : ℝ) :
    (∫ t in (0 : ℝ)..1, Real.cos (t * x)) =
      Real.sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [intervalIntegral.integral_comp_mul_right Real.cos hx]
    simp [integral_cos, Real.sinc_of_ne_zero hx,
      smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Abel regularization has the exact arctangent value. -/
theorem hilbertAbel_integral_eq {a : ℝ}
    (ha : 0 < a) :
    hilbertAbelIntegral a =
      Real.pi / 2 - Real.arctan a := by
  have he :=
    integrableOn_exp_mul_Ioi
      (neg_lt_zero.mpr ha) (0 : ℝ)
  have h1 : IntegrableOn
      (fun _ : ℝ => (1 : ℝ)) (uIoc 0 1) volume :=
    (continuous_const.intervalIntegrable
      (μ := volume) 0 1).def'
  have hprod : Integrable
      (Function.uncurry (fun t x : ℝ =>
        Real.exp (-a * x) * Real.cos (t * x)))
      ((volume.restrict (uIoc 0 1)).prod
        (volume.restrict (Ioi 0))) := by
    refine (h1.mul_prod he).mono' (by fun_prop) ?_
    refine Filter.Eventually.of_forall (fun p => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left
        (Real.abs_cos_le_one (p.1 * p.2))
        (Real.exp_pos (-a * p.2)).le
  calc
    hilbertAbelIntegral a =
        ∫ x in Ioi (0 : ℝ), ∫ t in (0 : ℝ)..1,
          Real.exp (-a * x) * Real.cos (t * x) := by
      unfold hilbertAbelIntegral
      simp_rw [intervalIntegral.integral_const_mul,
        hilbertAbel_sinc_cos]
    _ = ∫ t in (0 : ℝ)..1, ∫ x in Ioi (0 : ℝ),
          Real.exp (-a * x) * Real.cos (t * x) :=
      (intervalIntegral_integral_swap hprod).symm
    _ = ∫ t in (0 : ℝ)..1,
          a * (a ^ 2 + t ^ 2)⁻¹ := by
      simp_rw [hilbertAbel_cos_integral ha, div_eq_mul_inv]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        integral_inv_sq_add_sq ha.ne']
      simp [← mul_assoc, ha.ne', one_div,
        Real.arctan_inv_of_pos ha]

theorem hilbertAbel_integral_eq_sine (a : ℝ) :
    hilbertAbelIntegral a =
      ∫ x in Ioi (0 : ℝ),
        Real.exp (-a * x) * (Real.sin x / x) := by
  unfold hilbertAbelIntegral
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change Real.exp (-a * x) * Real.sinc x = _
  rw [Real.sinc_of_ne_zero (ne_of_gt hx)]

end Nuttall.DeficitI
