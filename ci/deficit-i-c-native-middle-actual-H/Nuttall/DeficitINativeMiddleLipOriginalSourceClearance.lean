import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts
import Nuttall.DeficitIPhysicalMomentSourceGeometry

/-! Original moment-source exclusion on the same true native
middle graph. Weak containment of the parent endpoint heights
suffices because a strict interior native point has strict
physical height by the checked speed receipt. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.LensHorizontalOverlap

set_option autoImplicit false

/-- A strict middle-lip point is neither on the cut nor on
one of the vertical moment rays. No uniform tube width,
ambient holomorphy, or contour representation is needed. -/
theorem CauchyPhysicalGraphHeightBudget.middleLip_off_original_source
    {W : ℝ→ℂ} {left right χ : ℝ→ℝ}
    {Len y₀ y₁ V a b s : ℝ} (leftLip : Bool)
    (D : CauchyPhysicalGraphHeightBudget W (if leftLip then left else right) Len y₀ y₁ V)
    (hs : s∈Ioo 0 Len) (hLo : -b≤y₀) (hHi : y₁≤b)
    (hOrder : left (W s).im<χ (W s).im ∧ χ (W s).im<right (W s).im)
    (hEnds : χ (-b)=a ∧ χ b=a) :
    (W s).im∈Ioo (-b) b ∧ W s∉curvedCut b χ ∧
      W s∉range (physicalMomentPoint a b χ) := by
  have hs' : s∈Icc 0 Len := Ioo_subset_Icc_self hs
  have hl := D.fromLeft s hs'
  have hr := D.fromRight s hs'
  have hl' : y₀<(W s).im := by
    by_contra! H
    have hh := mul_nonpos_of_nonneg_of_nonpos D.speed_pos.le (sub_nonpos.mpr H)
    linarith only [hl,hh,hs.1]
  have hr' : (W s).im<y₁ := by
    by_contra! H
    have hh := mul_nonpos_of_nonneg_of_nonpos D.speed_pos.le (sub_nonpos.mpr H)
    linarith only [hr,hh,hs.2]
  have hBand : (W s).im∈Ioo (-b) b := ⟨hLo.trans_lt hl',hr'.trans_le hHi⟩
  have hx := congrArg Complex.re (D.onGraph s hs')
  have hne : (W s).re≠χ (W s).im := by
    cases leftLip
    · have hx' : (W s).re=right (W s).im := by simpa [graphPoint,Complex.mul_re] using hx
      rw [hx']
      exact hOrder.2.ne'
    · have hx' : (W s).re=left (W s).im := by simpa [graphPoint,Complex.mul_re] using hx
      rw [hx']
      exact hOrder.1.ne
  have hCut : W s∉curvedCut b χ := fun hc => hne hc.2
  refine ⟨hBand,hCut,?_⟩
  rw [physicalMomentPoint_range_eq hEnds]
  intro h
  rcases h with hc|hray
  · exact hCut hc
  · rcases hray.2 with h1|h2
    · exact hBand.1.not_ge h1
    · exact hBand.2.not_ge h2

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyPhysicalGraphHeightBudget.middleLip_off_original_source
