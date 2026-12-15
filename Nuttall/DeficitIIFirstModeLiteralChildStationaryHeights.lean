import Nuttall.DeficitIIFirstModeNativeParallelChildStationaryEndpoints

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation Nuttall.DeficitI.LensHorizontalOverlap
noncomputable section

set_option maxHeartbeats 1500000 in
/-- Derivatives on the actual parallel child come from the already
certified physical arclength curve; there is no derivative receipt
to supply separately from the graph and inverse chart. -/
theorem firstMode_stopped_parallel_stationary_heights_of_literal
    {q : Scales} {O : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {dlo dhi ρ stop σ : ℝ}
    (D : PhysicalEndpointInverseCertificate O F q.R q.S dlo dhi q.K)
    (tip bank : Bool) (C : Chart q O Fc Fc₁ Fc₂ D.Z D.Z₁ σ)
    (hρ : 0 < ρ) (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hLower : 2*(q.C₁*ρ) ≤ stop) (hUpper : stop < q.S)
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    (hLit : W.StoppedRadialLiteral D (endpointLensUpper tip bank) true ρ q.c₁ q.C₁ stop)
    (i : Fin W.cells.count) {s : ℝ}
    (hs : s ∈ (W.cells.source i).support) (hZero : ((W.cells.source i).tangent s).im = 0) :
    ((W.cells.source i).point s).im ∈
      ({((W.cells.source i).point 0).im,((W.cells.source i).point W.length).im} : Set ℝ) := by
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  let j := endpointLensUpper tip bank
  let d := q.C₁*ρ
  let u := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
  let L := cauchyCurveArclength u (2*d) stop
  let P := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r))
    u (2*d) (d/2) q.S
  let v := cauchyCurveArclengthTangent u (2*d) (d/2) q.S
  have HW : CauchyNativeParentArcCell (W.cells.source i) P v L (W.start i)
      (d8LensSubdivisionCurvature dlo dhi q.K ρ q.C₁) W.length :=
    CauchyPhysicalNativeArcRefinement.LiteralParent.cell hLit i
  have RP := D.regular_lensParallel j hρ q.c₁_pos hC hSmall hdlo hdhi hLower hUpper
  have hD (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt P (v t) t :=
    RP.arclengthParam.toFiniteArcData.tangent t (Ioo_subset_Icc_self ht)
  exact firstMode_native_parallel_child_stationary_endpoint
    D tip bank C hρ hdlo hdhi hSmall hLower hUpper HW hD hs hZero

/-- The middle arclength chart also supplies its own derivative and
height budget from the exact graph regularity receipt. -/
theorem firstMode_stopped_middle_stationary_heights_of_regular_graph
    {A : CauchyAnalyticSource} {g : ℝ → ℝ} {v w : ℝ → ℂ}
    {lo b c hi m M V a κ len s : ℝ}
    (D : CauchyRegularCurveData (graphPoint g) v w lo b c hi m M V)
    (W : CauchyNativeParentArcCell A (cauchyCurveArclengthParam (graphPoint g) v b lo hi)
      (cauchyCurveArclengthTangent v b lo hi) (cauchyCurveArclength v b c) a κ len)
    (hs : s ∈ A.support) (hZero : (A.tangent s).im = 0) :
    (A.point s).im ∈ ({(A.point 0).im,(A.point len).im} : Set ℝ) := by
  exact firstMode_native_middle_child_stationary_endpoint W D.physicalGraphHeightBudget
    (fun t ht => D.arclengthParam.toFiniteArcData.tangent t (Ioo_subset_Icc_self ht)) hs hZero

end
end Nuttall.DeficitII
