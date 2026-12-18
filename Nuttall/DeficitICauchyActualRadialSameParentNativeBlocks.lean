import Nuttall.DeficitICauchyActualMiddleSameParentNativeBlocks
import Nuttall.DeficitICauchyLensTurnChord
import Nuttall.DeficitICauchyLensTurnParallelJoin

/-! Off-diagonal cells of any single true native radial parent:
the model radius gives the arclength chord on the actual turn
or the actual stopped parallel arm. Apply the same physical
finite-contact Schur lemma without replacing the chosen cells. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar

noncomputable section

namespace Nuttall.DeficitI

set_option maxHeartbeats 1000000 in
theorem d8ActualRadial_sameParent_nativeCells_blocks
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    {q : Scales} {O : ℂ} {F : ℂ → ℂ} {dlo dhi ρ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate O F q.R q.S dlo dhi q.K)
    (bank parallel : Bool)
    (hρ : 0 < ρ) (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hLower : 2*(q.C₁*ρ) ≤ stop) (hUpper : stop < q.S)
    (H : W.StoppedRadialLiteral D bank parallel ρ q.c₁ q.C₁ stop)
    {i j : Fin W.cells.count} (hij : i ≠ j)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let c := (((10/9 : ℝ)*dhi)*d8LensTurnSpeedCap dlo)⁻¹
    ∃ T U : CauchyArcOp, ‖T‖ ≤ 1/(2*c) ∧ ‖U‖ ≤ 1/(2*c) ∧
      CauchyEndpointBlockRep (W.cells.source i).support (W.cells.source j).support
        (W.cells.source i).point (W.cells.source j).point (W.cells.source j).tangent σ T ∧
      CauchyEndpointBlockRep (W.cells.source j).support (W.cells.source i).support
        (W.cells.source j).point (W.cells.source i).point (W.cells.source i).tangent τ U := by
  intro c
  let d := q.C₁*ρ
  let a := if parallel then 2*d else d
  let b := if parallel then stop else 2*d
  let ψ := fun r => D.Z (lensTransition ρ q.c₁ q.C₁ bank r)
  let v := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ bank
  let w := d8PhysicalLensTurnDD D.Z₁ D.Z₂ ρ q.c₁ q.C₁ bank
  let L := cauchyCurveArclength v a b
  let γ := cauchyCurveArclengthParam ψ v a (d/2) q.S
  let ν := cauchyCurveArclengthTangent v a (d/2) q.S
  have HT : W.LiteralParent γ ν (d8LensSubdivisionCurvature dlo dhi q.K ρ q.C₁) L := H
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hV : 0 < d8LensTurnSpeedCap dlo := by unfold d8LensTurnSpeedCap; positivity
  have hc : 0 < c := inv_pos.mpr (mul_pos (mul_pos (by norm_num) hdhi) hV)
  have ha : 0 ≤ a := by
    cases parallel
    · exact (mul_pos hC hρ).le
    · exact mul_nonneg (by norm_num) (mul_pos hC hρ).le
  have R : CauchyRegularCurveData ψ v w (d/2) a b q.S
      ((7/8 : ℝ)*dhi⁻¹) (d8LensTurnAccelCap dlo q.K ρ q.C₁) (d8LensTurnSpeedCap dlo) := by
    cases parallel
    · exact D.regular_lensTurn bank hρ q.c₁_pos hC hSmall hdlo hdhi (hLower.trans_lt hUpper)
    · exact D.regular_lensParallel bank hρ q.c₁_pos hC hSmall hdlo hdhi hLower hUpper
  have hChord : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, c*|t-s| ≤ ‖γ t-γ s‖ :=
    D.radial_arclength_chord_lower bank hdlo hdhi ha R
  exact W.chord_sameParent_nativeCells_blocks hc (by
    simpa only [HT.parentLength,HT.point] using hChord) hij hσ hτ

end Nuttall.DeficitI
