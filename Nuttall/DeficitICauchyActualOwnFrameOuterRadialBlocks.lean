import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitICauchyNativeFrameSeparatedCell
import Nuttall.DeficitICauchyLensCircleTransition
import Nuttall.DeficitICauchyLensRayTransition

/-! On one actual endpoint, each circle cell and the real outward
vertical ray are quantitatively separated from the true turn and
parallel, on either bank. Same-tip collars are deliberately separate:
the adjacent collar touches the actual turn. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar

noncomputable section

namespace Nuttall.DeficitI

def d8EndpointCircleOrRay : Option (Fin 24) → CauchyLensEndpointPiece
  | some i => .inl i
  | none => .inr none

set_option maxHeartbeats 800000 in
theorem d8ActualOwnFrame_outerRadialCell_blocks
    (E : CauchyLensEndpointAssemblyData)
    {q : Scales} {F : ℂ → ℂ} {dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F q.R q.S dlo dhi q.K)
    (hLinear : E.chart.linear = D.Z₁ 0)
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ q.C₁) (hSmall : 2*q.c₁ ≤ q.C₁)
    (bank : Bool) {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L a κ m : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ m)
    (hPhys : A.closedSource ⊆
      (D.Z ∘ lensTransition E.ρ q.c₁ q.C₁ bank) '' Icc (q.C₁*E.ρ) q.S)
    (hK : 1 ≤ K) (hm : m ≤ K*E.ρ) (k : Option (Fin 24))
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let p := d8EndpointCircleOrRay k
    ∃ T U : CauchyArcOp, ‖T‖ ≤ 2*K*E.C ∧ ‖U‖ ≤ 2*K*E.C ∧
      CauchyEndpointBlockRep (E.analyticSource p).support A.support
        (E.analyticSource p).point A.point A.tangent σ T ∧
      CauchyEndpointBlockRep A.support (E.analyticSource p).support
        A.point (E.analyticSource p).point (E.analyticSource p).tangent τ U := by
  dsimp only
  have hρ : 0 < E.ρ := E.ρ_pos
  have hδ : 0 < E.ρ/2 := by positivity
  have hδρ : E.ρ/2 ≤ E.ρ := by linarith only [hρ]
  have hC₀ : 0 < q.C₁ := by linarith only [hdhi,hC]
  have hGap : ∀ s ∈ E.support (d8EndpointCircleOrRay k), ∀ w ∈ A.closedSource,
      E.ρ/2 ≤ ‖E.point (d8EndpointCircleOrRay k) s-w‖ := by
    intro s hs w hw
    obtain ⟨r,hr,hrw⟩ := hPhys hw
    have hrw' : D.Z (lensTransition E.ρ q.c₁ q.C₁ bank r) = w := hrw
    cases k with
    | none =>
      have hs' : 0 ≤ s := (show 0 < s from hs).le
      have hr' : 0 ≤ r := (mul_nonneg hC₀.le hρ.le).trans hr.1
      have hf : 0 ≤ (3/8 : ℝ)*‖D.Z₁ 0‖*r := by positivity
      change E.ρ/2 ≤ ‖E.outRay s-w‖
      rw [← hrw']
      exact (by linarith only [hs',hf] :
        E.ρ/2 ≤ (E.ρ+s)/2+(3/8 : ℝ)*‖D.Z₁ 0‖*r).trans
          (E.ray_transition_distance D hLinear hdhi q.c₁_pos hC₀ hSmall bank hr hs')
    | some i =>
      change E.ρ/2 ≤ ‖E.cellPoint i s-w‖
      rw [norm_sub_rev _ w,← hrw']
      exact (by linarith only [hρ] : E.ρ/2 ≤ (4/5 : ℝ)*E.ρ).trans
        (E.cell_transition_distance D hdhi hC bank i s hr)
  obtain ⟨T,U,hT,hU,hTR,hUR⟩ := E.separated_nativeCell_blocks_of_gap J hρ hδ hδρ
    rfl hK hm (d8EndpointCircleOrRay k) hGap hσ hτ
  have hRatio : E.ρ/(E.ρ/2) = 2 := by
    field_simp [ne_of_gt hδ] <;> ring
  exact ⟨T,U,by simpa only [hRatio] using hT,by simpa only [hRatio] using hU,hTR,hUR⟩

end Nuttall.DeficitI
