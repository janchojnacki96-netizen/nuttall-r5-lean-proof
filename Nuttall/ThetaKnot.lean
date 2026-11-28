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

/-- The last active index uses the strict cutoff, including at a knot. -/
noncomputable def lastActiveTheta (u : ℝ) : ℕ :=
  ⌈Real.exp (2*u)⌉₊-1

theorem exp_two_mul_le_lastActiveTheta_succ (u : ℝ) :
    Real.exp (2*u) ≤ ((lastActiveTheta u : ℝ) + 1) := by
  have hp : 0 < ⌈Real.exp (2*u)⌉₊ :=
    Nat.lt_ceil.2 (by exact_mod_cast Real.exp_pos (2*u))
  have h : lastActiveTheta u + 1 = ⌈Real.exp (2*u)⌉₊ := by
    unfold lastActiveTheta
    omega
  exact (Nat.le_ceil _).trans_eq (by exact_mod_cast h.symm)

theorem le_lastActiveTheta_iff {n : ℕ} (hn : 0 < n) (u : ℝ) :
    n ≤ lastActiveTheta u ↔ (n : ℝ) < Real.exp (2*u) := by
  rw [← Nat.lt_ceil]
  unfold lastActiveTheta
  omega

/-- Even with the strict convention at a knot, a bin below the previous
cutoff's floor lies inside the previous window. -/
theorem le_cutoff_of_lastActiveTheta_lt {K : ℕ} {u b : ℝ}
    (hK : lastActiveTheta u < K) (hb : (K : ℝ) ≤ Real.exp (2*b)) : u ≤ b := by
  have hcast : (lastActiveTheta u : ℝ) + 1 ≤ (K : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hK
  have he := (exp_two_mul_le_lastActiveTheta_succ u).trans (hcast.trans hb)
  have := Real.exp_le_exp.mp he
  linarith

theorem lastActiveTheta_le_cutoff_index {K : ℕ} {u b : ℝ}
    (hu : u ≤ b) (hb : Real.exp (2*b) < (K : ℝ) + 1) : lastActiveTheta u ≤ K := by
  by_contra! h
  have h' := (le_lastActiveTheta_iff (Nat.succ_pos K) u).mp h
  push_cast at h'
  exact (not_lt_of_ge (h'.le.trans (Real.exp_le_exp.mpr (by linarith)))) hb

end Nuttall
