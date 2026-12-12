import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitII

/-- The relative remainder budget is strictly positive
under the physical amplitude assumptions. -/
theorem phaseSign_relative_budget_pos
    {A β κ : ℝ}
    (hA : 0 < A)
    (hβ : 0 < β)
    (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) :
    0 < (1 - κ ^ 2) * β ^ 2 * A ^ 2 := by
  have hκ : 0 < 1 - κ ^ 2 := by
    have hprod :
        0 < (1 - κ) * (1 + κ) :=
      mul_pos (sub_pos.mpr hκ1) (by linarith)
    nlinarith only [hprod]
  exact mul_pos
    (mul_pos hκ (pow_pos hβ 2))
    (pow_pos hA 2)

/-- Odd phase, Z = -A.

The exact real quotient identity and the relative
remainder estimate are explicit hypotheses.

The algebraic implication does not require separate
positivity assumptions: they are already sufficient
for the relative error budget in the intended application.
-/
theorem phaseSign_negative
    {A β κ R Q : ℝ}
    (hQ : Q = (1 - A) ^ 2 - β ^ 2 * A ^ 2 + R)
    (hclose : |1 - A| ≤ κ * β * A)
    (hR : |R| < (1 - κ ^ 2) * β ^ 2 * A ^ 2) :
    Q < 0 := by
  have hnonneg : 0 ≤ κ * β * A :=
    (abs_nonneg _).trans hclose

  have hsq :
      (1 - A) ^ 2 ≤ (κ * β * A) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg hnonneg]
    exact hclose

  have hR' :
      R < (1 - κ ^ 2) * β ^ 2 * A ^ 2 :=
    lt_of_le_of_lt (le_abs_self R) hR

  calc
    Q = (1 - A) ^ 2 - β ^ 2 * A ^ 2 + R :=
      hQ
    _ ≤ (κ * β * A) ^ 2 - β ^ 2 * A ^ 2 + R :=
      add_le_add_right
        (sub_le_sub_right hsq _) _
    _ = R - (1 - κ ^ 2) * β ^ 2 * A ^ 2 := by
      ring
    _ < 0 := sub_neg.mpr hR'

/-- Even phase, Z = A.

A nonnegative amplitude, beta in [0,1], and an
absolute remainder strictly smaller than one suffice.
-/
theorem phaseSign_positive
    {A β R Q : ℝ}
    (hQ : Q = (1 + A) ^ 2 - β ^ 2 * A ^ 2 + R)
    (hA : 0 ≤ A)
    (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1)
    (hR : |R| < 1) :
    0 < Q := by
  have hβsq : β ^ 2 ≤ 1 := by
    have h := sq_le_sq'
      (show -(1 : ℝ) ≤ β by linarith)
      hβ1
    simpa only [one_pow] using h

  have hprod :
      0 ≤ (1 - β ^ 2) * A ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hβsq) (sq_nonneg A)

  have hnonneg :
      0 ≤ 2 * A + (1 - β ^ 2) * A ^ 2 :=
    add_nonneg
      (mul_nonneg (by linarith) hA)
      hprod

  have hRlow : -1 < R :=
    (abs_lt.mp hR).1

  calc
    0 < 1 + R := by
      linarith only [hRlow]
    _ ≤ 1 + R + (2 * A + (1 - β ^ 2) * A ^ 2) :=
      le_add_of_nonneg_right hnonneg
    _ = Q := by
      rw [hQ]
      ring

end Nuttall.DeficitII
