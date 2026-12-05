import Nuttall.MiddleParityMargin
import Nuttall.MiddlePreciseUpperBound

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- Above rank 649 the parity replay itself covers the zero-deficit
corner, so no additional Schur certificate is needed. -/
theorem signRegularWronskians_two_mul_of_upperMiddleParity
    {r : ℕ} (hr : 650 ≤ r) (hr' : r < 1312)
    (hall : middleParityRows.all MiddleParityRow.check = true) :
    signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_middleLayerAndCorner (by omega) hr'
  · intro row hrow h₁ h₂ p k hk hkp hpr hd u hu hub
    exact middleParityMargin_of_all_rows hall (by omega) hk hkp hpr hrow h₁ h₂
      (by simp [Nat.not_lt.mpr hr]) hu hub
  · intro row hrow h₁ h₂ u hu hub hno
    have H := middleParityMargin_of_all_rows hall (r:=r) (p:=r) (k:=r)
      (by omega) (by omega) le_rfl le_rfl hrow h₁ h₂
      (by simp [Nat.not_lt.mpr hr]) hu hub
    rw [show 2*r-r+r-2 = r+r-2 by omega] at H
    exact shiftedMomentWronskian_pos_of_symmetric_margin le_rfl hu hno H

/-- Below rank 650 only the zero-deficit Schur corner remains as an
explicit input; all positive-deficit and outer-slice work is supplied. -/
theorem signRegularWronskians_two_mul_of_lowerMiddleSchur
    {r : ℕ} (hr : 33 ≤ r) (hr' : r < 650)
    (hall : middleParityRows.all MiddleParityRow.check = true)
    (hcorner : ∀ row ∈ middlePreciseSliceCutoffs, row.1.firstRank ≤ r → r ≤ row.1.lastRank →
      ∀ u : ℝ, 0 < u → u ≤ row.1.cutoff →
      (∀ n : ℕ, 0 < n → u ≠ thetaKnot n) → 0 < shiftedMomentWronskian r r u) :
    signRegularWronskians (2*r) r := by
  refine signRegularWronskians_two_mul_of_middleLayerAndCorner hr (by omega) ?_ hcorner
  intro row hrow h₁ h₂ p k hk hkp hpr hd u hu hub
  exact middleParityMargin_of_all_rows hall hr hk hkp hpr hrow h₁ h₂
    (by simpa only [ite_eq_left hr'] using hd) hu hub

#print axioms signRegularWronskians_two_mul_of_upperMiddleParity
#print axioms signRegularWronskians_two_mul_of_lowerMiddleSchur

end Nuttall
