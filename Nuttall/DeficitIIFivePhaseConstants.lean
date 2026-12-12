import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Exact elementary inequalities for the five residue classes in Tempo §9. -/

namespace Nuttall.DeficitII

theorem fivePhase_gap_and_order :
    let B : ℝ := 2 * Real.log 2
    0 < 3 * B - Real.pi ∧ 3 * B - Real.pi < B ∧
    0 < 6 * B - 2 * Real.pi ∧ 6 * B - 2 * Real.pi < 2 * B ∧
    2 * B < 8 * B - 2 * Real.pi ∧ 8 * B - 2 * Real.pi < 4 * B ∧
    4 * B < 2 * Real.pi ∧ 2 * Real.pi - 4 * B < 6 * B - 2 * Real.pi := by
  dsimp only
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hplo := Real.pi_gt_d2
  have hphi := Real.pi_lt_d2
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

end Nuttall.DeficitII
