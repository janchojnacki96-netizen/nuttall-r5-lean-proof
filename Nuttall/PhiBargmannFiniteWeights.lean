import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

namespace Nuttall

open scoped BigOperators

/-- On the leading p-by-p block every (ρ^{i+j}) is at least
(ρ^{2(p-1)}). Thus a weighted Bessel bound controls the unweighted
sum of squares with precisely the manuscript's radius factor. -/
theorem bargmann_finiteSquares_le_weighted {p : ℕ} (a : Fin p × Fin p → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1) :
    (∑ i, ‖a i‖^2) ≤ (ρ⁻¹)^(2*(p-1)) *
      ∑ i, ‖a i‖^2 * ρ^(i.1.val+i.2.val) := by
  have H : (∑ i, ‖a i‖^2)*ρ^(2*(p-1)) ≤
      ∑ i, ‖a i‖^2*ρ^(i.1.val+i.2.val) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hi := i.1.isLt
    have hj := i.2.isLt
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ.le hr (show i.1.val+i.2.val ≤ 2*(p-1) by omega))
      (sq_nonneg _)
  have := (le_div_iff₀ (pow_pos hρ _)).2 H
  simpa only [div_eq_mul_inv, inv_pow, mul_comm] using this

#print axioms bargmann_finiteSquares_le_weighted

end Nuttall
