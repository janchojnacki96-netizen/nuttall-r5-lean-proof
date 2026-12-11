import Nuttall.DeficitICauchyArclengthMeasureTransport
import Nuttall.DeficitICauchyPhysicalRowMeasureTransport
import Nuttall.DeficitICauchyArcNormalTraces

/-! Transfer a weighted parameter operator to its exact native
unit-speed arclength counterpart. This changes representations only;
it does not reverse a source or prove one more norm estimate. -/

noncomputable section

open Complex MeasureTheory Filter Set
open scoped ENNReal

namespace Nuttall.DeficitI

def d8SpeedParamUnitKernel (γ η v : ℝ → ℂ) (σ : ℂ) (s t : ℝ) : ℂ :=
  cauchyArcCauchyScale σ * (cauchyCurveUnitTangent (v t)/(γ t-η s))

private theorem d8CurveClampedSpeedMeasure_ae (v : ℝ → ℂ) (a b : ℝ) :
    ∀ᵐ x ∂d8CurveClampedSpeedMeasure v a b, x ∈ Icc a b := by
  have h : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc a b), x ∈ Icc a b :=
    ae_restrict_mem measurableSet_Icc
  exact h.filter_mono (withDensity_absolutelyContinuous
    ((volume : Measure ℝ).restrict (Icc a b))
    (fun x => ENNReal.ofReal ‖v (d8HeightClamp a b x)‖)).ae_le

theorem cauchyPhysicalRow_toArclength
    {γS vS wS γT vT wT : ℝ → ℂ}
    {loS aS bS hiS mS MS VS loT aT bT hiT mT MT VT : ℝ}
    (DS : CauchyRegularCurveData γS vS wS loS aS bS hiS mS MS VS)
    (DT : CauchyRegularCurveData γT vT wT loT aT bT hiT mT MT VT) (σ : ℂ) :
    let μS := d8CurveClampedSpeedMeasure vS aS bS
    let μT := d8CurveClampedSpeedMeasure vT aT bT
    let LS := cauchyCurveArclength vS aS bS
    let LT := cauchyCurveArclength vT aT bT
    let νS := (volume : Measure ℝ).restrict (Icc 0 LS)
    let νT := (volume : Measure ℝ).restrict (Icc 0 LT)
    let zS := cauchyCurveArclengthParam γS vS aS loS hiS
    let zT := cauchyCurveArclengthParam γT vT aT loT hiT
    let uS := cauchyCurveArclengthTangent vS aS loS hiS
    ∀ T : Lp ℂ 2 μS →L[ℂ] Lp ℂ 2 μT,
    (∀ f : Lp ℂ 2 μS, (T f : ℝ → ℂ) =ᵐ[μT]
      fun s => ∫ t, d8SpeedParamUnitKernel γS γT vS σ s t*f t ∂μS) →
    ∃ Q : Lp ℂ 2 νS →L[ℂ] Lp ℂ 2 νT,
      ‖Q‖ ≤ ‖T‖ ∧
      ∀ f : Lp ℂ 2 νS, (Q f : ℝ → ℂ) =ᵐ[νT]
        fun s => ∫ t, (cauchyArcCauchyScale σ*(uS t/(zS t-zT s)))*f t ∂νS := by
  intro μS μT LS LT νS νT zS zT uS T hRow
  let pS := fun t => cauchyCurveArclength vS aS (d8HeightClamp aS bS t)
  let qS := fun t => cauchyCurveArclengthInv vS aS loS hiS (d8HeightClamp 0 LS t)
  let qT := fun s => cauchyCurveArclengthInv vT aT loT hiT (d8HeightClamp 0 LT s)
  have HS := DS.arclength_measurePreserving_pair
  have HT := DT.arclength_measurePreserving_pair
  have hpS : MeasurePreserving pS μS νS := HS.1
  have hqS : MeasurePreserving qS νS μS := HS.2.1
  have hqT : MeasurePreserving qT νT μT := HT.2.1
  have hνS : ∀ᵐ t ∂νS, t ∈ Icc 0 LS := ae_restrict_mem measurableSet_Icc
  have hνT : ∀ᵐ s ∂νT, s ∈ Icc 0 LT := ae_restrict_mem measurableSet_Icc
  have hInv : ∀ᵐ t ∂νS, pS (qS t) = t :=
    hνS.mono fun t ht => (HS.2.2.2.1 t ht).2
  let γSc := fun t => γS (d8HeightClamp aS bS t)
  let γTc := fun s => γT (d8HeightClamp aT bT s)
  let vSc := fun t => vS (d8HeightClamp aS bS t)
  let K := d8SpeedParamUnitKernel γSc γTc vSc σ
  have hClamp : Continuous (d8HeightClamp aS bS) := by unfold d8HeightClamp; fun_prop
  have hγCon : ContinuousOn γS (Icc aS bS) := fun t ht =>
    (DS.curve_deriv t (DS.compact_subset ht)).continuousAt.continuousWithinAt
  have hγm : Measurable γSc := (hγCon.comp_continuous hClamp (d8HeightClamp_mem DS.ordered)).measurable
  have hvm : Measurable vSc :=
    ((DS.velocity_continuousOn.mono DS.compact_subset).comp_continuous
      hClamp (d8HeightClamp_mem DS.ordered)).measurable
  have hK (s : ℝ) : Measurable (K s) := by
    change Measurable (fun t : ℝ => cauchyArcCauchyScale σ *
      ((‖vSc t‖⁻¹ • vSc t)/(γSc t-γTc s)))
    fun_prop
  have hμS := d8CurveClampedSpeedMeasure_ae vS aS bS
  have hμT := d8CurveClampedSpeedMeasure_ae vT aT bT
  have hTR (f : Lp ℂ 2 μS) : (T f : ℝ → ℂ) =ᵐ[μT]
      fun s => ∫ t, K s t*f t ∂μS := by
    filter_upwards [hRow f,hμT] with s hF hs
    rw [hF]
    apply integral_congr_ae
    filter_upwards [hμS] with t ht
    change d8SpeedParamUnitKernel γS γT vS σ s t*f t =
      d8SpeedParamUnitKernel γSc γTc vSc σ s t*f t
    simp only [d8SpeedParamUnitKernel,γSc,γTc,vSc,d8HeightClamp_eq hs,d8HeightClamp_eq ht]
  obtain ⟨Q,hQ,hQR⟩ := cauchyPhysicalRow_transport hpS hqS hqT hInv K hK T hTR
  refine ⟨Q,hQ,?_⟩
  intro f
  filter_upwards [hQR f,hνT] with s hR hs
  rw [hR]
  apply integral_congr_ae
  filter_upwards [hνS] with t ht
  have hSt : cauchyCurveArclengthInv vS aS loS hiS t ∈ Icc aS bS := DS.inverse_mem ht
  have hTs : cauchyCurveArclengthInv vT aT loT hiT s ∈ Icc aT bT := DT.inverse_mem hs
  change d8SpeedParamUnitKernel γSc γTc vSc σ (qT s) (qS t)*f t =
    (cauchyArcCauchyScale σ*(uS t/(zS t-zT s)))*f t
  simp only [d8SpeedParamUnitKernel,γSc,γTc,vSc,qS,qT,d8HeightClamp_eq ht,d8HeightClamp_eq hs,
    d8HeightClamp_eq hSt,d8HeightClamp_eq hTs,zS,zT,uS,
    cauchyCurveArclengthParam,cauchyCurveArclengthTangent]

end Nuttall.DeficitI
