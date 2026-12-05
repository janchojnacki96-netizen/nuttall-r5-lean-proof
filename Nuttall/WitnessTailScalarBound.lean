import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Nuttall

open scoped BigOperators

private theorem exp_twelve_lower : (140000:ℝ) ≤ Real.exp 12 := by
  have H := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 12 by norm_num) 17
  norm_num [Finset.sum_range_succ, Nat.factorial] at H
  linarith only [H]

/-- At the earliest quadrature endpoint u=3, a tangent lower bound
for the inner exponential already beats the entire moment growth. -/
theorem witness_moment_tail_exponent {t L u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hL : L ≤ 256) (hu : 3 ≤ u) :
    t+u+L*u - Real.pi*Real.exp (4*(t+u))/2 ≤ -60000-u := by
  have hD : (100000:ℝ) ≤ Real.pi*Real.exp 12/2 := by
    have H := mul_le_mul Real.pi_gt_three.le exp_twelve_lower
      (by norm_num : (0:ℝ) ≤ 140000) Real.pi_pos.le
    linarith only [H]
  have hE : Real.exp 12*Real.exp (4*(u-3)) ≤ Real.exp (4*(t+u)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [ht]
  have hg : (100000:ℝ)*(1+4*(u-3)) ≤ Real.pi*Real.exp (4*(t+u))/2 := by
    calc
      _ ≤ 100000*Real.exp (4*(u-3)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [add_comm] using Real.add_one_le_exp (4*(u-3))
      _ ≤ (Real.pi*Real.exp 12/2)*Real.exp (4*(u-3)) :=
        mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
      _ = Real.pi*(Real.exp 12*Real.exp (4*(u-3)))/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE Real.pi_pos.le) (by norm_num)
  have hLu := mul_le_mul_of_nonneg_right hL (show 0 ≤ u by linarith only [hu])
  linarith only [hg,hLu,ht',hu]

#print axioms witness_moment_tail_exponent

end Nuttall
