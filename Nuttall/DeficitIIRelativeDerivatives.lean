import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Nuttall.DeficitII

/-- Explicit relative derivative comparison for
Tempo (20). The common leading scale L is positive. -/
theorem phaseAmplitude_relative_derivatives
    {h th L eps0 rho : ℝ}
    (hL : 0 < L)
    (heps : 0 ≤ eps0)
    (hrho0 : 0 ≤ rho)
    (hrho1 : rho < 1)
    (hH : |h + L * eps0| ≤ rho * L * eps0)
    (hTheta : |th + L| ≤ rho * L) :
    th ≤ -(1 - rho) * L ∧
    0 < (1 - rho) * L ∧
    |h| ≤
      ((1 + rho) / (1 - rho)) * eps0 * |th| := by
  have hd : 0 < 1 - rho :=
    sub_pos.mpr hrho1

  have hmargin : 0 < (1 - rho) * L :=
    mul_pos hd hL

  have ht :
      th ≤ -(1 - rho) * L := by
    have hh := (abs_le.mp hTheta).2
    linarith only [hh]

  have htneg : th < 0 := by
    linarith only [ht, hmargin]

  have htabs :
      (1 - rho) * L ≤ |th| := by
    rw [abs_of_neg htneg]
    linarith only [ht]

  have hHabs :
      |h| ≤ (1 + rho) * L * eps0 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hH
    have hLe : 0 ≤ L * eps0 :=
      mul_nonneg hL.le heps
    apply abs_le.mpr
    constructor <;> linarith only [hlo, hhi, hLe]

  have hcoef :
      0 ≤ ((1 + rho) / (1 - rho)) * eps0 :=
    mul_nonneg
      (div_nonneg (by linarith) hd.le) heps

  refine ⟨ht, hmargin, hHabs.trans ?_⟩

  calc
    (1 + rho) * L * eps0 =
        (((1 + rho) / (1 - rho)) * eps0) *
          ((1 - rho) * L) := by
      field_simp [hd.ne'] <;> ring
    _ ≤ (((1 + rho) / (1 - rho)) * eps0) *
          |th| :=
      mul_le_mul_of_nonneg_left htabs hcoef

/-- The comparison factor tends to one as rho tends
to zero; this is its exact algebraic form. -/
theorem phaseAmplitude_relative_factor
    {rho : ℝ} (hrho : rho < 1) :
    (1 + rho) / (1 - rho) =
      1 + 2 * rho / (1 - rho) := by
  have hn : 1 - rho ≠ 0 :=
    ne_of_gt (sub_pos.mpr hrho)
  field_simp [hn] <;> ring

end Nuttall.DeficitII
