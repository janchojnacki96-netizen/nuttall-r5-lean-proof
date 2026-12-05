import Nuttall.MomentSchurPhaseLossConstants
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

namespace Nuttall

/-- Bellotti–Wong's published bound, after changing the main term
from the one without a constant to the manuscript's with 7/8.
The decomposition is stated separately from the external counting
result, so it introduces no zeta-specific axiom. -/
theorem schurPhase_count_center_error {N v : ℝ} (hv : 0<v)
    (h : |N - v/(2*Real.pi)*Real.log (v/(2*Real.pi*Real.exp 1))| ≤
      0.10076*Real.log v + 0.24460*Real.log (Real.log v) + 8.08344) :
    |N - (v/(2*Real.pi)*(Real.log (v/(2*Real.pi))-1)+7/8)| ≤
      0.10076*Real.log v + 0.24460*Real.log (Real.log v) + 8.08344 + 7/8 := by
  have E : v/(2*Real.pi*Real.exp 1) = (v/(2*Real.pi))/(Real.exp 1) := by
    rw [div_div]
  rw [E,Real.log_div (by positivity) (Real.exp_pos _).ne',Real.log_exp] at h
  have H := abs_sub (N-v/(2*Real.pi)*(Real.log (v/(2*Real.pi))-1)) (7/8:ℝ)
  rw [show |(7/8:ℝ)|=7/8 by norm_num] at H
  rw [sub_add_eq_sub_sub]
  linarith only [H,h]

theorem schurPhase_source_error_le_50 {v : ℝ}
    (hlog : 0<Real.log v) (hv : Real.log v≤25) :
    0.10076*Real.log v + 0.24460*Real.log (Real.log v) + 8.08344 + 7/8 ≤ 50 := by
  linarith only [Real.log_le_sub_one_of_pos hlog,hv]

theorem schurPhase_source_error_le_two_log {v : ℝ} (hv : 10≤Real.log v) :
    0.10076*Real.log v + 0.24460*Real.log (Real.log v) + 8.08344 + 7/8 ≤ 2*Real.log v := by
  have hlog : 0<Real.log v := by linarith only [hv]
  linarith only [Real.log_le_sub_one_of_pos hlog,hv]

#print axioms schurPhase_count_center_error
#print axioms schurPhase_source_error_le_50
#print axioms schurPhase_source_error_le_two_log

end Nuttall
