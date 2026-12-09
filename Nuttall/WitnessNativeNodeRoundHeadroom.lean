import Nuttall.WitnessFourierNodeRoundBudget

namespace Nuttall

/-- The measured precision of the native node propagation is enough
for the stronger radius used when checking independent center data. -/
theorem witness142_node_round_budget_with_replay_headroom {a : ℝ} (ha : a ≤ 832) :
    (1048576:ℝ)*(32768:ℝ)^4*(2:ℝ)^(-5000:ℤ)*Real.exp a ≤
      Real.exp 832*(2:ℝ)^(-4782:ℤ) := by
  rw [show (32768:ℝ) = (2:ℝ)^(15:ℕ) by norm_num,
    witness_node_round_budget_of_power 15 5000,mul_comm (Real.exp 832)]
  have hw : (2:ℝ)^(20+((15*4:ℕ):ℤ)-5000) ≤ (2:ℝ)^(-4782:ℤ) := by
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact mul_le_mul hw (Real.exp_le_exp.mpr ha) (Real.exp_nonneg _) (by positivity)

theorem witness500_node_round_budget_with_replay_headroom {a : ℝ} (ha : a ≤ 1600) :
    (1048576:ℝ)*(131072:ℝ)^4*(2:ℝ)^(-9000:ℤ)*Real.exp a ≤
      Real.exp 1600*(2:ℝ)^(-8758:ℤ) := by
  rw [show (131072:ℝ) = (2:ℝ)^(17:ℕ) by norm_num,
    witness_node_round_budget_of_power 17 9000,mul_comm (Real.exp 1600)]
  have hw : (2:ℝ)^(20+((17*4:ℕ):ℤ)-9000) ≤ (2:ℝ)^(-8758:ℤ) := by
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact mul_le_mul hw (Real.exp_le_exp.mpr ha) (Real.exp_nonneg _) (by positivity)

#print axioms witness142_node_round_budget_with_replay_headroom
#print axioms witness500_node_round_budget_with_replay_headroom

end Nuttall
