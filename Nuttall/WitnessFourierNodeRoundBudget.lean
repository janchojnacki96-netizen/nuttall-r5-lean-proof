import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Nuttall

/-- Convert the local error budget, summed over `2^h` nodes, to
a single dyadic power without evaluating giant rationals. -/
theorem witness_node_round_budget_of_power (h : ℕ) (p : ℤ) :
    (1048576:ℝ)*((2:ℝ)^h)^4*(2:ℝ)^(-p) = (2:ℝ)^(20+((h*4:ℕ):ℤ)-p) := by
  have hb : (2:ℝ) ≠ 0 := by norm_num
  rw [show (1048576:ℝ) = (2:ℝ)^(20:ℤ) by norm_num,← pow_mul,
    ← zpow_natCast,← zpow_add₀ hb,← zpow_add₀ hb,sub_eq_add_neg]

/-- At the rank-142 mesh the accumulated fixed-point node bound leaves
139 binary places before the tightened radius allowance. -/
theorem witness142_node_round_budget {a : ℝ} (ha : a ≤ 832) :
    (1048576:ℝ)*(32768:ℝ)^4*(2:ℝ)^(-5000:ℤ)*Real.exp a ≤
      Real.exp 832*(2:ℝ)^(-4781:ℤ) := by
  rw [show (32768:ℝ) = (2:ℝ)^(15:ℕ) by norm_num, witness_node_round_budget_of_power 15 5000]
  have hw : (2:ℝ)^(20+((15*4:ℕ):ℤ)-5000) ≤ (2:ℝ)^(-4781:ℤ) := by
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [mul_comm (Real.exp 832)]
  exact mul_le_mul hw (Real.exp_le_exp.mpr ha) (Real.exp_nonneg _) (by positivity)

/-- At the rank-500 mesh the analogous gap is 155 binary places. -/
theorem witness500_node_round_budget {a : ℝ} (ha : a ≤ 1600) :
    (1048576:ℝ)*(131072:ℝ)^4*(2:ℝ)^(-9000:ℤ)*Real.exp a ≤
      Real.exp 1600*(2:ℝ)^(-8757:ℤ) := by
  rw [show (131072:ℝ) = (2:ℝ)^(17:ℕ) by norm_num, witness_node_round_budget_of_power 17 9000]
  have hw : (2:ℝ)^(20+((17*4:ℕ):ℤ)-9000) ≤ (2:ℝ)^(-8757:ℤ) := by
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [mul_comm (Real.exp 1600)]
  exact mul_le_mul hw (Real.exp_le_exp.mpr ha) (Real.exp_nonneg _) (by positivity)

#print axioms witness142_node_round_budget
#print axioms witness500_node_round_budget

end Nuttall
