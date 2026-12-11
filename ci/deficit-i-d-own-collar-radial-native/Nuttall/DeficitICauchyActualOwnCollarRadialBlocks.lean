import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitICauchyNativeCellSeparatedBlock
import Nuttall.DeficitICauchySubcellCompression
import Nuttall.DeficitICauchyLensCollarTurnWholeSchur
import Nuttall.DeficitICauchyLensCollarParallelWholeArc

/-! The real same-bank old collar versus the literal native cells
of the turn or parallel continuation. Restrict the genuine existing
whole-parent operators by arclength translation and zero extension;
the touching collar/turn seam is not replaced by a positive gap. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar

noncomputable section

namespace Nuttall.DeficitI

theorem CauchyLensEndpointAssemblyData.collar_nativeCell_compress
    (E : CauchyLensEndpointAssemblyData) (j : Bool)
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L a κ m : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ m)
    (ha : 0 ≤ a) (hL : a+m ≤ L)
    {σ τ : ℂ} {T U : CauchyArcOp}
    (hT : CauchyEndpointBlockRep (Icc 0 (E.collar j).len) (Icc 0 L) (E.collar j).point γ v σ T)
    (hU : CauchyEndpointBlockRep (Icc 0 L) (Icc 0 (E.collar j).len) γ (E.collar j).point (E.collar j).velocity τ U) :
    let p : CauchyLensEndpointPiece := .inr (some j)
    ∃ T' U' : CauchyArcOp, ‖T'‖ ≤ ‖T‖ ∧ ‖U'‖ ≤ ‖U‖ ∧
      CauchyEndpointBlockRep (E.analyticSource p).support A.support
        (E.analyticSource p).point A.point A.tangent σ T' ∧
      CauchyEndpointBlockRep A.support (E.analyticSource p).support
        A.point (E.analyticSource p).point (E.analyticSource p).tangent τ U' := by
  let p : CauchyLensEndpointPiece := .inr (some j)
  have h0 : (0:ℝ)+(E.collar j).len ≤ (E.collar j).len := by simp
  have h0' : (0:ℝ) ≤ 0 := le_rfl
  obtain ⟨T',hT',hTR⟩ := cauchyEndpointBlock_subcells (a := 0) (b := a)
    (ℓ := (E.collar j).len) (m := m) h0' ha h0 hL hT
  obtain ⟨U',hU',hUR⟩ := cauchyEndpointBlock_subcells (a := a) (b := 0)
    (ℓ := m) (m := (E.collar j).len) ha h0' hL h0 hU
  simp only [zero_add] at hTR hUR
  have hS : (E.analyticSource p).support = Icc 0 (E.collar j).len :=
    E.analyticSource_support p
  rw [← hS,← J.support] at hTR hUR
  exact ⟨T',U',hT',hU',
    CauchyEndpointBlockRep.congrOn A.support_measurable
      (fun _ hs => (E.analyticSource_point p (E.analyticSource_support p ▸ hs)).symm)
      (fun _ ht => (J.point ht).symm)
      (fun _ ht => (J.tangent ht).symm) hTR,
    CauchyEndpointBlockRep.congrOn (E.analyticSource p).support_measurable
      (fun _ ht => (J.point ht).symm)
      (fun _ hs => (E.analyticSource_point p (E.analyticSource_support p ▸ hs)).symm)
      (fun _ hs => (E.analyticSource_tangent p (E.analyticSource_support p ▸ hs)).symm) hUR⟩

set_option maxHeartbeats 800000 in
theorem d8ActualOwnCollar_nativeTurnCell_blocks
    (E : CauchyLensEndpointAssemblyData) (j : Bool) {q : Scales}
    {F : ℂ → ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F q.R q.S dlo dhi q.K)
    (hZ : E.chart.Z = D.Z) (hStop : (E.collar j).stop = q.C₁*E.ρ)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hCap : 2*(q.C₁*E.ρ) < q.S)
    {A : CauchyAnalyticSource} {a κ m : ℝ} (ha : 0 ≤ a)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let d := q.C₁*E.ρ
    let ψ := fun u => D.Z (lensTransition E.ρ q.c₁ q.C₁ j u)
    let w := d8PhysicalLensTurnD D.Z₁ E.ρ q.c₁ q.C₁ j
    let L := cauchyCurveArclength w d (2*d)
    let γ := cauchyCurveArclengthParam ψ w d (d/2) q.S
    let v := cauchyCurveArclengthTangent w d (d/2) q.S
    let B := (((10/9 : ℝ)*dhi)*d8LensTurnSpeedCap dlo)/2
    let p : CauchyLensEndpointPiece := .inr (some j)
    CauchyNativeParentArcCell A γ v L a κ m → a+m ≤ L →
    ∃ T U : CauchyArcOp, ‖T‖ ≤ B ∧ ‖U‖ ≤ B ∧
      CauchyEndpointBlockRep (E.analyticSource p).support A.support
        (E.analyticSource p).point A.point A.tangent σ T ∧
      CauchyEndpointBlockRep A.support (E.analyticSource p).support
        A.point (E.analyticSource p).point (E.analyticSource p).tangent τ U := by
  intro d ψ w L γ v B p J hL
  have hC₀ : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have H := (E.collar j).wholeTurn_touchingOperators D hZ hStop E.ρ_pos q.c₁_pos
    hC₀ hSmall hdlo hdhi hCap hσ hτ
  simp only [E.side j] at H
  obtain ⟨T,U,hT,hU,hTR,hUR⟩ := H
  obtain ⟨T',U',hT',hU',hTR',hUR'⟩ := E.collar_nativeCell_compress j J ha hL hTR hUR
  exact ⟨T',U',hT'.trans hT,hU'.trans hU,hTR',hUR'⟩

set_option maxHeartbeats 800000 in
theorem d8ActualOwnCollar_nativeParallelCell_blocks
    (E : CauchyLensEndpointAssemblyData) (j : Bool) {q : Scales}
    {F : ℂ → ℂ} {dlo dhi stop : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F q.R q.S dlo dhi q.K)
    (hZ : E.chart.Z = D.Z) (hStop : (E.collar j).stop = q.C₁*E.ρ)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hLower : 2*(q.C₁*E.ρ) ≤ stop) (hUpper : stop < q.S)
    {A : CauchyAnalyticSource} {a κ m : ℝ} (ha : 0 ≤ a)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let d := q.C₁*E.ρ
    let ψ := fun u => D.Z (lensTransition E.ρ q.c₁ q.C₁ j u)
    let w := d8PhysicalLensTurnD D.Z₁ E.ρ q.c₁ q.C₁ j
    let L := cauchyCurveArclength w (2*d) stop
    let γ := cauchyCurveArclengthParam ψ w (2*d) (d/2) q.S
    let v := cauchyCurveArclengthTangent w (2*d) (d/2) q.S
    let B := (((10/9 : ℝ)*dhi)*d8LensTurnSpeedCap dlo)/(2*Real.pi)
    let p : CauchyLensEndpointPiece := .inr (some j)
    CauchyNativeParentArcCell A γ v L a κ m → a+m ≤ L →
    ∃ T U : CauchyArcOp, ‖T‖ ≤ B ∧ ‖U‖ ≤ B ∧
      CauchyEndpointBlockRep (E.analyticSource p).support A.support
        (E.analyticSource p).point A.point A.tangent σ T ∧
      CauchyEndpointBlockRep A.support (E.analyticSource p).support
        A.point (E.analyticSource p).point (E.analyticSource p).tangent τ U := by
  intro d ψ w L γ v B p J hL
  have hC₀ : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  obtain ⟨_,_,T,U,hT,hU,hTR,hUR⟩ := (E.collar j).parallel_wholeArc_separatedOperators
    D j hZ hStop E.ρ_pos q.c₁_pos hC₀ hSmall hdlo hdhi hLower hUpper hσ hτ
  obtain ⟨T',U',hT',hU',hTR',hUR'⟩ := E.collar_nativeCell_compress j J ha hL hTR hUR
  exact ⟨T',U',hT'.trans hT,hU'.trans hU,hTR',hUR'⟩

end Nuttall.DeficitI
