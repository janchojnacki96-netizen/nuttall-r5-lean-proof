import Nuttall.SchurCentralDiagBin
import Nuttall.ShiftLegendreCentral

namespace Nuttall

open Polynomial
open scoped BigOperators Polynomial

/-- A coarse lower bound on the signed central sum from absolute single-mode
bounds. Some windows pass this test without fine signed interpolation. -/
theorem schurSigned_lower_of_absolute_budget {l K : ℕ} {u : ℝ} (B : ℕ → ℝ)
    (hB : ∀ n ∈ Finset.Icc 2 K, 0 ≤ B n ∧
      |(shiftCore (2*l) (l+1) (thetaKnot n/u)*shiftSignMatrix (l+1))
        (Fin.last l) (Fin.last l)| ≤ B n) :
    -(∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹*B n) ≤
      ∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹*
        aeval ((thetaKnot n/u)^2) (shiftedLegendre l) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro n hn
  have H := (hB n hn).2
  rw [shiftCore_last_diag_eq_shiftedLegendre] at H
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (abs_le.mp H).1 (inv_nonneg.mpr (Real.sqrt_nonneg _))

#print axioms schurSigned_lower_of_absolute_budget

end Nuttall
