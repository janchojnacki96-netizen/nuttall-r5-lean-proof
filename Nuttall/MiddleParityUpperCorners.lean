import Nuttall.MiddleParityMargin
import Nuttall.MiddleParityReplayAll
import Nuttall.ShiftDeterminantMargin

namespace Nuttall

/-- All upper-middle zero-deficit Wronskians in the certified inner slice,
outside the knots. The parity replay itself supplies the corner bound. -/
theorem shiftedMomentWronskian_pos_upperMiddleParity
    {r : ℕ} (hr : 650 ≤ r) (hr' : r ≤ 1311)
    (row : FiniteSliceCutoff × ℕ) (hrow : row ∈ middlePreciseSliceCutoffs)
    (h₁ : row.1.firstRank ≤ r) (h₂ : r ≤ row.1.lastRank)
    {u : ℝ} (hu : 0 < u) (hub : u ≤ row.1.cutoff)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
    0 < shiftedMomentWronskian r r u := by
  have H := middleParityMargin_of_all_rows middleParityRows_all_checked
    (r:=r) (p:=r) (k:=r) (by omega) (by omega) le_rfl le_rfl hrow h₁ h₂
    (by simp [Nat.not_lt.mpr hr]) hu hub
  rw [show 2*r-r+r-2 = r+r-2 by omega] at H
  exact shiftedMomentWronskian_pos_of_symmetric_margin le_rfl hu hno H

#print axioms shiftedMomentWronskian_pos_upperMiddleParity

end Nuttall
