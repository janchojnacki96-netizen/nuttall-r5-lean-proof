import Nuttall.LimitTwoTailAvoidance
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! Upper bounds for normalized root factors and truncated theta
weights, used by the one-coordinate estimate in §3. -/
namespace Nuttall.LimitTwo
open scoped BigOperators

theorem normalized_root_factor_upper {x u : ℝ} (r : ℂ)
    (hx : 0 ≤ x) (hxu : x ≤ u) :
    ‖(x : ℂ)-r‖/(1+‖r‖) ≤ 1+u := by
  apply (div_le_iff₀ (by positivity : 0 < 1+‖r‖)).mpr
  calc
    _ ≤ ‖(x:ℂ)‖ + ‖r‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      nlinarith only [hxu, mul_nonneg (hx.trans hxu) (norm_nonneg r)]

theorem normalized_exp_factor_upper {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (4*(u-v))-1| ≤ Real.exp (4*u) := by
  have E : Real.exp (4*(u-v)) ≤ Real.exp (4*u) :=
    Real.exp_le_exp.mpr (by linarith)
  have H : 1 ≤ Real.exp (4*u) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  exact abs_le.mpr ⟨by linarith [Real.exp_pos (4*(u-v))], by linarith⟩

private theorem invSqrt_le_sqrt_step (n : ℕ) :
    (Real.sqrt (n+1))⁻¹ ≤ 2*(Real.sqrt (n+1)-Real.sqrt n) := by
  let a := Real.sqrt (n+1 : ℝ)
  let b := Real.sqrt (n : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hsq : a^2-b^2=1 := by
    dsimp [a,b]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  change a⁻¹ ≤ 2*(a-b)
  rw [← one_div]
  apply (div_le_iff₀ ha).mpr
  nlinarith only [hsq, sq_nonneg (a-b)]

theorem sum_invSqrt_le (N : ℕ) :
    (∑ j ∈ Finset.range N, (Real.sqrt (j+1))⁻¹) ≤ 2*Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih, invSqrt_le_sqrt_step N]

/-- At most N active indices, with N ≤ exp(2u), give total weight
at most 2 exp u. A subcollection obeys the same bound. -/
theorem sum_invSqrt_le_exp {N : ℕ} (u : ℝ) (hN : (N : ℝ) ≤ Real.exp (2*u)) :
    (∑ j ∈ Finset.range N, (Real.sqrt (j+1))⁻¹) ≤ 2*Real.exp u := by
  refine (sum_invSqrt_le N).trans ?_
  have h := Real.sqrt_le_sqrt hN
  rw [show 2*u = u+u by ring, Real.exp_add, ← sq, Real.sqrt_sq_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h
  linarith

#print axioms normalized_root_factor_upper
#print axioms normalized_exp_factor_upper
#print axioms sum_invSqrt_le_exp
end Nuttall.LimitTwo
