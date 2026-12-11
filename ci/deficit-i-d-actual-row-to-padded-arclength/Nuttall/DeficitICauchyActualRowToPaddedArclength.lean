import Nuttall.DeficitICauchyRestrictedBlockPadding
import Nuttall.DeficitICauchyActualRowToArclength

/-! Existing speed-weighted physical graph rows in the same full-line
padded operator interface as the existing circle, lens and ray blocks. -/

noncomputable section

open Complex MeasureTheory Filter Set
open scoped ENNReal

namespace Nuttall.DeficitI

theorem cauchyPhysicalRow_toPaddedArclength
    {γS vS wS γT vT wT : ℝ → ℂ}
    {loS aS bS hiS mS MS VS loT aT bT hiT mT MT VT : ℝ}
    (DS : CauchyRegularCurveData γS vS wS loS aS bS hiS mS MS VS)
    (DT : CauchyRegularCurveData γT vT wT loT aT bT hiT mT MT VT) (σ : ℂ) :
    let μS := d8CurveClampedSpeedMeasure vS aS bS
    let μT := d8CurveClampedSpeedMeasure vT aT bT
    let LS := cauchyCurveArclength vS aS bS
    let LT := cauchyCurveArclength vT aT bT
    let zS := cauchyCurveArclengthParam γS vS aS loS hiS
    let zT := cauchyCurveArclengthParam γT vT aT loT hiT
    let uS := cauchyCurveArclengthTangent vS aS loS hiS
    ∀ T : Lp ℂ 2 μS →L[ℂ] Lp ℂ 2 μT,
    (∀ f : Lp ℂ 2 μS, (T f : ℝ → ℂ) =ᵐ[μT]
      fun s => ∫ t, d8SpeedParamUnitKernel γS γT vS σ s t*f t ∂μS) →
    ∃ P : CauchyArcOp, ‖P‖ ≤ ‖T‖ ∧
      CauchyEndpointBlockRep (Icc 0 LT) (Icc 0 LS) zT zS uS σ P := by
  intro μS μT LS LT zS zT uS T hRow
  obtain ⟨Q,hQ,hQR⟩ := cauchyPhysicalRow_toArclength DS DT σ T hRow
  have hS : MeasurableSet (Icc 0 LT) := measurableSet_Icc
  exact ⟨cauchyRestrictedBlockToFullLine hS Q,
    (cauchyRestrictedBlockToFullLine_norm_le hS Q).trans hQ,
    cauchyRestrictedBlockToFullLine_physical hS hQR⟩

end Nuttall.DeficitI
