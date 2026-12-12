module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Nuttall.DeficitI

open MeasureTheory Set

/-- Finite Dirichlet tail, using only FTC on the positive interval. -/
theorem hilbertSine_tail_bound {R B : ℝ}
    (hR : 0 < R) (hRB : R ≤ B) :
    |∫ x in R..B, Real.sin x / x| ≤ 2 / R := by
  have hp : ∀ x ∈ uIcc R B, 0 < x := by
    rw [uIcc_of_le hRB]
    exact fun x hx => hR.trans_le hx.1
  have hid : Continuous (fun x : ℝ => x) := continuous_id
  have hs : IntervalIntegrable (fun x : ℝ => Real.sin x / x) volume R B :=
    (Real.continuous_sin.continuousOn.div hid.continuousOn
      (fun x hx => ne_of_gt (hp x hx))).intervalIntegrable
  have hc : IntervalIntegrable (fun x : ℝ => Real.cos x / x ^ 2) volume R B :=
    (Real.continuous_cos.continuousOn.div (hid.pow 2).continuousOn
      (fun x hx => pow_ne_zero 2 (ne_of_gt (hp x hx)))).intervalIntegrable
  have hi : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume R B :=
    ((hid.pow 2).continuousOn.inv₀
      (fun x hx => pow_ne_zero 2 (ne_of_gt (hp x hx)))).intervalIntegrable
  -- Exact integral of the decreasing weight's derivative.
  have hdi : ∀ x ∈ uIcc R B,
      HasDerivAt (-(fun y : ℝ => y⁻¹)) ((x ^ 2)⁻¹) x := by
    intro x hx
    simpa only [neg_neg] using (hasDerivAt_inv (ne_of_gt (hp x hx))).neg
  have hiFTC : (∫ x in R..B, (x ^ 2)⁻¹) = R⁻¹ - B⁻¹ := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hdi hi
    change (∫ x in R..B, (x ^ 2)⁻¹) = -(B⁻¹) - (-(R⁻¹)) at hh
    linarith only [hh]
  -- FTC applied directly to cos x / x.
  have hd : ∀ x ∈ uIcc R B,
      HasDerivAt (fun y : ℝ => Real.cos y / y)
        (-(Real.sin x / x) - Real.cos x / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (hp x hx)
    have hId : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
    have hd' : HasDerivAt (fun y : ℝ => Real.cos y / y)
        ((-Real.sin x * x - Real.cos x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_cos x).fun_div hId hx0
    convert hd' using 1 <;> field_simp [hx0] <;> ring
  have hFTC : (∫ x in R..B, -(Real.sin x / x) - Real.cos x / x ^ 2) =
      Real.cos B / B - Real.cos R / R :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hs.neg.sub hc)
  change (∫ x in R..B, (-(fun x : ℝ => Real.sin x / x)) x - Real.cos x / x ^ 2) = _ at hFTC
  rw [intervalIntegral.integral_sub hs.neg hc] at hFTC
  change (∫ x in R..B, -(Real.sin x / x)) - (∫ x in R..B, Real.cos x / x ^ 2) = _ at hFTC
  rw [intervalIntegral.integral_neg] at hFTC
  have heq : (∫ x in R..B, Real.sin x / x) =
      Real.cos R / R - Real.cos B / B - ∫ x in R..B, Real.cos x / x ^ 2 := by
    linarith only [hFTC]
  -- |cos| ≤ 1, so only the integral of x⁻² remains.
  have hcosInt : |∫ x in R..B, Real.cos x / x ^ 2| ≤ R⁻¹ - B⁻¹ := by
    rw [← hiFTC, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hRB ?_ hi
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg x), ← one_div]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one x) (sq_nonneg x)
  have hcos (x : ℝ) (hx : 0 < x) : |Real.cos x / x| ≤ x⁻¹ := by
    rw [abs_div, abs_of_pos hx, ← one_div]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one x) hx.le
  have hcr := hcos R hR
  have hcb := hcos B (hR.trans_le hRB)
  rw [heq]
  calc
    _ ≤ |Real.cos R / R - Real.cos B / B| + |∫ x in R..B, Real.cos x / x ^ 2| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (Real.cos R / R - Real.cos B / B)
          (-(∫ x in R..B, Real.cos x / x ^ 2))
    _ ≤ |Real.cos R / R| + |Real.cos B / B| + |∫ x in R..B, Real.cos x / x ^ 2| := by
      apply add_le_add_left
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (Real.cos R / R) (-(Real.cos B / B))
    _ ≤ R⁻¹ + B⁻¹ + (R⁻¹ - B⁻¹) := by linarith only [hcr, hcb, hcosInt]
    _ = _ := by rw [div_eq_mul_inv]; ring

end Nuttall.DeficitI

