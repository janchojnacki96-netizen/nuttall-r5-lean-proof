import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Nuttall

/-- The knot associated with theta index `n` in Section 4.1. -/
noncomputable def thetaKnot (n : ℕ) : ℝ := Real.log (n : ℝ) / 2

theorem thetaKnot_lt_iff (n : ℕ) (hn : 0 < n) (u : ℝ) :
    thetaKnot n < u ↔ (n : ℝ) < Real.exp (2*u) := by
  unfold thetaKnot
  rw [div_lt_iff₀ (by norm_num : 0 < (2 : ℝ)), mul_comm u 2,
    Real.log_lt_iff_lt_exp (by exact_mod_cast hn)]

theorem exp_thetaKnot (n : ℕ) (hn : 0 < n) :
    Real.exp (thetaKnot n) = Real.sqrt (n : ℝ) := by
  rw [thetaKnot, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by exact_mod_cast hn)]
  congr 1
  ring

end Nuttall
