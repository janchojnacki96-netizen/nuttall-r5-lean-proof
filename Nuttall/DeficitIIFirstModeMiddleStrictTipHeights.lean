import Nuttall.DeficitIIFirstModeNativeMiddlePairClearance

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensHorizontalOverlap
noncomputable section
set_option autoImplicit false

/-- All three closed native middle-band height intervals are strictly
inside the physical tip levels. The positive fixed-width collar also
makes the two outermost endpoints strict. -/
theorem firstMode_native_central_splice_strict_tip_heights
    (stop : D10ActualStoppedContour) {b : ℝ}
    (hLower : -b ≤ ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im)
    (hUpper : ((stop.E true).chart.Z (-(stop.Q.t₀:ℂ))).im ≤ b)
    (hOrder : c64CentralLo stop ≤ c64CentralHi stop) :
    (-b < c64CentralLo stop ∧ c64CentralHi stop < b) ∧
    ∀ tip, -b < c73SpliceLo stop tip ∧ c73SpliceHi stop tip < b := by
  have hω := (d8AxisFixedWidth_admissible stop.Q).1
  have hLo : -b < c64CentralLo stop := by
    unfold c64CentralLo
    linarith only [hLower,hω]
  have hHi : c64CentralHi stop < b := by
    unfold c64CentralHi
    linarith only [hUpper,hω]
  refine ⟨⟨hLo,hHi⟩,?_⟩
  intro tip
  cases tip
  · constructor
    · simp only [c73SpliceLo,Bool.false_eq_true,if_false]
      linarith only [hLower,hω]
    · simpa only [c73SpliceHi,Bool.false_eq_true,if_false] using hOrder.trans_lt hHi
  · constructor
    · simpa only [c73SpliceLo,if_true] using hLo.trans_le hOrder
    · simp only [c73SpliceHi,if_true]
      linarith only [hUpper,hω]

end
end Nuttall.DeficitII
