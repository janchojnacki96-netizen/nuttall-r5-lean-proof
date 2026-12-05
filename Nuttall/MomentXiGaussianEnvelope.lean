import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall

open Filter
open scoped Topology

/-- An absolutely Gaussian-bounded series is no larger than a
geometric series started at the first positive index. -/
theorem momentXi_sum_gaussian_le {f : ℕ → ℝ} {X A : ℝ} (hX : 3≤X) (hA : 0≤A)
    (h : ∀ n : ℕ, |f n|≤A*Real.exp (-X*((n:ℝ)+1)^2/2)) :
    |∑' n : ℕ, f n|≤3*A*Real.exp (-X/2) := by
  let C := A*Real.exp (-X/2)
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3)
    (by norm_num : (2/3:ℝ)<1)
  have hS : HasSum (fun n : ℕ => C*(2/3:ℝ)^n) (C*3) := by
    have H := hg.hasSum.mul_left C
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)<1)] at H
    convert H using 1 <;> norm_num
  have he : Real.exp (-(3:ℝ)/2)≤2/3 := by
    rw [neg_div,Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith only [Real.add_one_le_exp (3/2:ℝ)])
  have hb (n : ℕ) : ‖f n‖≤C*(2/3:ℝ)^n := by
    rw [Real.norm_eq_abs]
    refine (h n).trans ?_
    have hn : 0≤(n:ℝ) := by positivity
    have hp : (n:ℝ)+1≤((n:ℝ)+1)^2 := by nlinarith only [sq_nonneg (n:ℝ),hn]
    have H₁ := mul_le_mul_of_nonneg_left hp (show 0≤X by linarith)
    have H₂ := mul_le_mul_of_nonneg_right hX hn
    have H := Real.exp_le_exp.mpr (show -X*((n:ℝ)+1)^2/2≤-X/2+(n:ℝ)*(-(3:ℝ)/2) by
      nlinarith only [H₁,H₂])
    calc
      _ ≤ A*Real.exp (-X/2+(n:ℝ)*(-(3:ℝ)/2)) := mul_le_mul_of_nonneg_left H hA
      _ = C*(Real.exp (-(3:ℝ)/2))^n := by rw [Real.exp_add,Real.exp_nat_mul]; simp [C,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_nonneg _) he _) (by dsimp [C]; positivity)
  have H := tsum_of_norm_bounded hS hb
  rw [Real.norm_eq_abs] at H
  exact H.trans_eq (by dsimp [C]; ring)

/-- Eventually the double exponential beats any fixed exponential
multiplier, with exp(-t) as an explicit integrable comparison. -/
theorem momentXi_superexp_eventually_le (A κ : ℝ) (hκ : 1≤κ) :
    ∀ᶠ t:ℝ in atTop, Real.exp (A*t-κ*Real.exp (4*t))≤Real.exp (-t) := by
  filter_upwards [eventually_ge_atTop (|A|+1)] with t ht
  have ht₀ : 0≤t := by linarith only [ht,abs_nonneg A]
  have H := Real.sum_le_exp_of_nonneg (show 0≤4*t by positivity) 3
  norm_num [Finset.sum_range_succ] at H
  have he : t^2≤Real.exp (4*t) := by nlinarith only [H,ht₀,sq_nonneg t]
  have hA : A+1≤t := by linarith only [ht,le_abs_self A]
  have H₁ := mul_le_mul_of_nonneg_right hA ht₀
  have H₂ := mul_le_mul_of_nonneg_right hκ (Real.exp_nonneg (4*t))
  apply Real.exp_le_exp.mpr
  nlinarith only [he,H₁,H₂]

#print axioms momentXi_sum_gaussian_le
#print axioms momentXi_superexp_eventually_le

end Nuttall
