import Nuttall.DeficitIIFirstModeNativeMiddlePairClearance

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensHorizontalOverlap
noncomputable section
set_option autoImplicit false

/-- If the real level lies strictly between the two central ends,
no point of either closed splice has real height. -/
theorem firstMode_fixed_splice_windows_exclude_real
    (G : D10ActualStoppedContour)
    (hL : c64CentralLo G < 0) (hU : 0 < c64CentralHi G) :
    ∀ tip, (0:ℝ) ∉ Icc (c73SpliceLo G tip) (c73SpliceHi G tip) := by
  intro tip hz
  cases tip
  · have hh : (0:ℝ) ≤ c64CentralLo G := by
      simpa only [c73SpliceHi,Bool.false_eq_true,if_false] using hz.2
    exact (not_le_of_gt hL) hh
  · have hh : c64CentralHi G ≤ (0:ℝ) := by
      simpa only [c73SpliceLo,if_true] using hz.1
    exact (not_le_of_gt hU) hh

end
end Nuttall.DeficitII
