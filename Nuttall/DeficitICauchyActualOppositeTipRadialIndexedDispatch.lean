import Nuttall.DeficitICauchyActualSameTipRadialIndexedDispatch

/-! Actual added native radial cells at opposite tips, and the
exact projection of each fixed-tip radial index into the full
directed native contour. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation
noncomputable section
namespace Nuttall.DeficitI

set_option maxHeartbeats 1200000 in
theorem d8ActualOppositeTipRadial_blocks_from_literal
    {q : Scales} {A B : ℂ} {FU FUc FU₁ FU₂ FL FLc FL₁ FL₂ : ℂ → ℂ}
    {dlo dhi ρ b : ℝ}
    (U : PhysicalEndpointInverseCertificate A FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate B FL q.R q.S dlo dhi q.K)
    (CU : Chart q A FUc FU₁ FU₂ U.Z U.Z₁ 1) (CL : Chart q B FLc FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : A.im = b) (hB : B.im = -b) (hDepth : q.V*q.S ≤ b)
    (Vm : Option Bool → ℝ) (hVm : 0 < d8MiddleSpeedMax Vm)
    (hρ : 0 < ρ) (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hGap : ρ ≤ 2*q.V*(q.S-q.upper))
    {AU AL : CauchyAnalyticSource} (RU : CauchyPhysicalNativeArcRefinement AU)
    (RL : CauchyPhysicalNativeArcRefinement AL)
    (bankU bankL parU parL : Bool) {stopU stopL : ℝ}
    (hStopU : stopU ∈ Icc (2*(q.C₁*ρ)) q.upper) (hStopL : stopL ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (HU : RU.StoppedRadialLiteral U (endpointLensUpper true bankU) parU ρ q.c₁ q.C₁ stopU)
    (HL : RL.StoppedRadialLiteral L (endpointLensUpper false bankL) parL ρ q.c₁ q.C₁ stopL)
    (i : Fin RU.cells.count) (j : Fin RL.cells.count)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let K := d8ActualEntryCap q dlo dhi Vm
    let S := RU.cells.source i
    let Q := RL.cells.source j
    ∃ T V : CauchyArcOp, ‖T‖ ≤ K ∧ ‖V‖ ≤ K ∧
      CauchyEndpointBlockRep S.support Q.support S.point Q.point Q.tangent σ T ∧
      CauchyEndpointBlockRep Q.support S.support Q.point S.point S.tangent τ V := by
  intro K S Q
  let k := max 1 (d8LensNativeCellInverseScale dlo dhi q.C₁)⁻¹
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hK : 0 ≤ k := zero_le_one.trans (le_max_left _ _)
  have hCap : k/(2*Real.pi) ≤ K := d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm
    (by simp [d8ActualEntryBudgets,k])
  obtain ⟨T,V,hT,hV,hTR,hVR⟩ := d8ActualOppositeTips_radialNativeCells_blocks
    CU CL hA hB hDepth hρ hGap bankU bankL (HU.nativeCell i) (HL.nativeCell j)
    (HU.source_subset_literalModel i hρ hC hdlo hdhi hSmall hStopU)
    (HL.source_subset_literalModel j hρ hC hdlo hdhi hSmall hStopL)
    hσ hτ hK (HU.length_le_nativeScale i hρ hC hdlo hdhi) (HL.length_le_nativeScale j hρ hC hdlo hdhi)
  exact ⟨T,V,hT.trans hCap,hV.trans hCap,hTR,hVR⟩

def d8TipRadialToPhysical
    (E : Bool → CauchyLensEndpointAssemblyData) {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j)) (tip : Bool)
    (i : D8TipRadialIndex (fun bank par => R bank (.inl (tip,par)))) :
    CauchyPhysicalNativeCells.Index
      (CauchyPhysicalNativeCells.stoppedContourParents E M (fun bank j => (R bank j).cells)) :=
  ⟨.inr (i.1.1,.inl (tip,i.1.2)),i.2⟩

@[simp] theorem d8PhysicalSource_tipRadialIndex
    (E : Bool → CauchyLensEndpointAssemblyData) {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j)) (tip : Bool)
    (i : D8TipRadialIndex (fun bank par => R bank (.inl (tip,par)))) :
    CauchyPhysicalNativeCells.physicalSource
      (CauchyPhysicalNativeCells.stoppedContourParents E M (fun bank j => (R bank j).cells))
      (d8TipRadialToPhysical E R tip i) =
    d8TipRadialSource (fun bank par => R bank (.inl (tip,par))) i := rfl

end Nuttall.DeficitI
