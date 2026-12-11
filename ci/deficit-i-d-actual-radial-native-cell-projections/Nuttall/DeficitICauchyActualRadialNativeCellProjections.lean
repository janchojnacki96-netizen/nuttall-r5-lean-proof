import Nuttall.DeficitICauchyActualUniformOperatorGeometryInputs
import Nuttall.DeficitICauchyLensTurnParallelJoin

/-! Exact source and chart projections for a chosen native radial
child. All geometry comes from the original turn or actually
stopped parallel parent, never from just a closed image. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
noncomputable section
namespace Nuttall.DeficitI.CauchyPhysicalNativeArcRefinement.StoppedRadialLiteral

variable {A : CauchyAnalyticSource} {W : CauchyPhysicalNativeArcRefinement A}
  {q : Scales} {O : ℂ} {F : ℂ → ℂ} {dlo dhi ρ stop : ℝ}
  {D : PhysicalEndpointInverseCertificate O F q.R q.S dlo dhi q.K} {bank parallel : Bool}
  (H : W.StoppedRadialLiteral D bank parallel ρ q.c₁ q.C₁ stop)

include H

theorem nativeCell (i : Fin W.cells.count) :
    let d := q.C₁*ρ
    let a := if parallel then 2*d else d
    let b := if parallel then stop else 2*d
    let ψ := fun r => D.Z (lensTransition ρ q.c₁ q.C₁ bank r)
    let v := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ bank
    let L := cauchyCurveArclength v a b
    let γ := cauchyCurveArclengthParam ψ v a (d/2) q.S
    let ν := cauchyCurveArclengthTangent v a (d/2) q.S
    let κ := d8LensSubdivisionCurvature dlo dhi q.K ρ q.C₁
    CauchyNativeParentArcCell (W.cells.source i) γ ν L (W.start i) κ W.length := by
  intro d a b ψ v L γ ν κ
  exact (show W.LiteralParent γ ν κ L from H).cell i

theorem length_le_nativeScale (i : Fin W.cells.count)
    (hρ : 0 < ρ) (hC : 0 < q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi) :
    W.length ≤ max 1 (d8LensNativeCellInverseScale dlo dhi q.C₁)⁻¹*ρ :=
  (show W.LiteralParent _ _ (d8LensSubdivisionCurvature dlo dhi q.K ρ q.C₁) _ from H).radialLength_le
    i hdlo hdhi q.K_nonneg hρ hC

set_option maxHeartbeats 800000 in
theorem source_subset_literalModel (i : Fin W.cells.count)
    (hρ : 0 < ρ) (hC : 0 < q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hStop : stop ∈ Icc (2*(q.C₁*ρ)) q.upper) :
    ((W.cells.source i).closedSource) ⊆
      (D.Z ∘ lensTransition ρ q.c₁ q.C₁ bank) '' Icc (q.C₁*ρ) q.upper := by
  let d := q.C₁*ρ
  let a := if parallel then 2*d else d
  let b := if parallel then stop else 2*d
  let ψ := fun r => D.Z (lensTransition ρ q.c₁ q.C₁ bank r)
  let v := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ bank
  let w := d8PhysicalLensTurnDD D.Z₁ D.Z₂ ρ q.c₁ q.C₁ bank
  let L := cauchyCurveArclength v a b
  let γ := cauchyCurveArclengthParam ψ v a (d/2) q.S
  let ν := cauchyCurveArclengthTangent v a (d/2) q.S
  have hLit : W.LiteralParent γ ν (d8LensSubdivisionCurvature dlo dhi q.K ρ q.C₁) L := H
  have hSup : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hCap := hStop.1.trans_lt (hStop.2.trans_lt hSup)
  have HR : CauchyRegularCurveData ψ v w (d/2) a b q.S ((7/8 : ℝ)*dhi⁻¹)
      (d8LensTurnAccelCap dlo q.K ρ q.C₁) (d8LensTurnSpeedCap dlo) := by
    cases parallel
    · exact D.regular_lensTurn bank hρ q.c₁_pos hC hSmall hdlo hdhi hCap
    · exact D.regular_lensParallel bank hρ q.c₁_pos hC hSmall hdlo hdhi hStop.1 (hStop.2.trans_lt hSup)
  have hDa : d ≤ a := by
    cases parallel
    · exact le_rfl
    · have hd : 0 ≤ d := mul_nonneg hC.le hρ.le
      change d ≤ 2*d
      linarith only [hd]
  have hBb : b ≤ q.upper := by
    cases parallel
    · exact hStop.1.trans hStop.2
    · exact hStop.2
  have hImg := W.parentCarrier
  rw [hLit.point,hLit.parentLength,HR.arclengthParam_image] at hImg
  refine ((W.cells.source_subset_parent i).trans (le_of_eq hImg.symm)).trans ?_
  exact Set.image_mono (Icc_subset_Icc hDa hBb)

end Nuttall.DeficitI.CauchyPhysicalNativeArcRefinement.StoppedRadialLiteral
