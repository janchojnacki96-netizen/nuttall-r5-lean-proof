import Nuttall.FiniteScalarFirstNormTable
import Nuttall.ShiftCriticalSplit
import Nuttall.ShiftDeterminantMargin

namespace Nuttall

/-- The preprint's first worst-case scalar cell has positive shifted
moment Wronskians for every allowed order and every rank above 1450. -/
theorem shiftedMomentWronskian_pos_of_firstScalarCell {r p k : ℕ} {u : ℝ}
    (hr : 1450 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hu : 0 < u) (hub : u ≤ 229/100) (hK : lastActiveTheta u = 97) :
    0 < shiftedMomentWronskian (2*r-p) k u := by
  have hL : k ≤ 2*r-p := by omega
  apply shiftedMomentWronskian_pos_of_symmetric_margin hL hu (firstScalarCell_off_knots hub hK)
  rw [summedCorrectedShiftCore, activeThetaIndices_eq_Icc, hK]
  exact firstScalarCell_certified_margin hr hk hkp hpr hu hub hK

#print axioms shiftedMomentWronskian_pos_of_firstScalarCell

end Nuttall
