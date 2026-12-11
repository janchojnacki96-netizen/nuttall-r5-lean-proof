import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitICauchyNativeCellSeparatedBlock
import Nuttall.DeficitICauchySubcellCompression
import Nuttall.DeficitICauchyLensTurnParallelSchur

/-! Each actual turn cell against each actual parallel cell of the
same bank at the same tip: restrict both already bounded whole-arc
Schur blocks in the true translated arclength coordinates. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar

noncomputable section

namespace Nuttall.DeficitI

theorem CauchyNativeParentArcCell.compressRepresentedPair
    {A B : CauchyAnalyticSource} {γ v η u : ℝ → ℂ}
    {L M a b κ k ℓ m : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ ℓ)
    (K : CauchyNativeParentArcCell B η u M b k m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : a+ℓ ≤ L) (hM : b+m ≤ M)
    {σ τ : ℂ} {T U : CauchyArcOp}
    (hT : CauchyEndpointBlockRep (Icc 0 L) (Icc 0 M) γ η u σ T)
    (hU : CauchyEndpointBlockRep (Icc 0 M) (Icc 0 L) η γ v τ U) :
    ∃ T' U' : CauchyArcOp, ‖T'‖ ≤ ‖T‖ ∧ ‖U'‖ ≤ ‖U‖ ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T' ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U' := by
  obtain ⟨T',hT',hTR⟩ := cauchyEndpointBlock_subcells ha hb hL hM hT
  obtain ⟨U',hU',hUR⟩ := cauchyEndpointBlock_subcells hb ha hM hL hU
  rw [← J.support,← K.support] at hTR hUR
  exact ⟨T',U',hT',hU',
    CauchyEndpointBlockRep.congrOn B.support_measurable
      (fun _ hs => (J.point hs).symm) (fun _ ht => (K.point ht).symm)
      (fun _ ht => (K.tangent ht).symm) hTR,
    CauchyEndpointBlockRep.congrOn A.support_measurable
      (fun _ ht => (K.point ht).symm) (fun _ hs => (J.point hs).symm)
      (fun _ hs => (J.tangent hs).symm) hUR⟩

set_option maxHeartbeats 800000 in
theorem d8ActualOwnTurnParallel_nativeCells_blocks
    {q : Scales} {A₀ : ℂ} {F : ℂ → ℂ} {ρ dlo dhi stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F q.R q.S dlo dhi q.K) (j : Bool)
    (hρ : 0 < ρ) (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hLower : 2*(q.C₁*ρ) ≤ stop) (hUpper : stop < q.S)
    {A B : CauchyAnalyticSource} {a b κ k ℓ m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let d := q.C₁*ρ
    let ψ := fun u => D.Z (lensTransition ρ q.c₁ q.C₁ j u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    let L := cauchyCurveArclength w d (2*d)
    let M := cauchyCurveArclength w (2*d) stop
    let γ := cauchyCurveArclengthParam ψ w d (d/2) q.S
    let v := cauchyCurveArclengthTangent w d (d/2) q.S
    let η := cauchyCurveArclengthParam ψ w (2*d) (d/2) q.S
    let u := cauchyCurveArclengthTangent w (2*d) (d/2) q.S
    let C := (((10/9 : ℝ)*dhi)*d8LensTurnSpeedCap dlo)/2
    CauchyNativeParentArcCell A γ v L a κ ℓ → CauchyNativeParentArcCell B η u M b k m →
    a+ℓ ≤ L → b+m ≤ M →
    ∃ T U : CauchyArcOp, ‖T‖ ≤ C ∧ ‖U‖ ≤ C ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U := by
  intro d ψ w L M γ v η u C J K hL hM
  have hC₁ : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  obtain ⟨T,U,hT,hU,hTR,hUR⟩ := D.turn_parallel_touchingOperators j hρ q.c₁_pos hC₁
    hSmall hdlo hdhi hLower hUpper hσ hτ
  obtain ⟨T',U',hT',hU',hTR',hUR'⟩ := J.compressRepresentedPair K ha hb hL hM hTR hUR
  exact ⟨T',U',hT'.trans hT,hU'.trans hU,hTR',hUR'⟩

end Nuttall.DeficitI
