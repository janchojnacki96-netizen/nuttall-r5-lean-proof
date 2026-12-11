import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitICauchyNativeFrameSeparatedCell
import Nuttall.DeficitICauchyLensCollarOppositeTransition

/-! On the same physical tip, an old collar and either native
continuation of the other bank are separated at scale ρ by the
verified model sign margin. Both directed blocks retain signs. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar

noncomputable section

namespace Nuttall.DeficitI

set_option maxHeartbeats 800000 in
theorem d8ActualOwnCollar_oppositeRadialCell_blocks
    (E : CauchyLensEndpointAssemblyData) (j : Bool) {q : Scales}
    {F : ℂ → ℂ} {dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F q.R q.S dlo dhi q.K)
    (hZ : E.chart.Z = D.Z) (hStop : (E.collar j).stop = q.C₁*E.ρ)
    (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L a κ m : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ m)
    (hPhys : A.closedSource ⊆
      (D.Z ∘ lensTransition E.ρ q.c₁ q.C₁ (!j)) '' Icc (q.C₁*E.ρ) q.S)
    (hK : 1 ≤ K) (hm : m ≤ K*E.ρ)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let η := min 1 (q.c₁/((10/9 : ℝ)*dhi))
    let p : CauchyLensEndpointPiece := .inr (some j)
    ∃ T U : CauchyArcOp, ‖T‖ ≤ η⁻¹*K*E.C ∧ ‖U‖ ≤ η⁻¹*K*E.C ∧
      CauchyEndpointBlockRep (E.analyticSource p).support A.support
        (E.analyticSource p).point A.point A.tangent σ T ∧
      CauchyEndpointBlockRep A.support (E.analyticSource p).support
        A.point (E.analyticSource p).point (E.analyticSource p).tangent τ U := by
  intro η p
  let V := (10/9 : ℝ)*dhi
  have hV : 0 < V := mul_pos (by norm_num) hdhi
  have hηv : η ≤ q.c₁/V := min_le_right _ _
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη0 : 0 < η :=
    lt_min (by norm_num : (0:ℝ) < 1) (div_pos q.c₁_pos hV)
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  let δ := η*E.ρ
  have hδ : 0 < δ := mul_pos hη0 E.ρ_pos
  have hδρ : δ ≤ E.ρ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hη1 E.ρ_pos.le
  have hδ' : δ ≤ (q.c₁*E.ρ)/V := by
    calc
      δ ≤ (q.c₁/V)*E.ρ := mul_le_mul_of_nonneg_right hηv E.ρ_pos.le
      _ = (q.c₁*E.ρ)/V := by ring
  have hGap : ∀ s ∈ E.support p, ∀ w ∈ A.closedSource,
      δ ≤ ‖E.point p s-w‖ := by
    intro s hs w hw
    change s ∈ Icc 0 (E.collar j).len at hs
    change δ ≤ ‖(E.collar j).point s-w‖
    obtain ⟨r,hr,hEq⟩ := hPhys hw
    have hEq' : D.Z (lensTransition E.ρ q.c₁ q.C₁ (!j) r) = w := hEq
    rw [← hEq']
    apply hδ'.trans
    simpa only [E.side j] using (E.collar j).oppositeTransition_distance D hZ hStop
      E.ρ_pos q.c₁_pos hC hSmall hdhi hs hr
  obtain ⟨T,U,hT,hU,hTR,hUR⟩ := E.separated_nativeCell_blocks_of_gap J E.ρ_pos hδ hδρ rfl
    hK hm p hGap hσ hτ
  have hRatio : E.ρ/δ = η⁻¹ := by
    dsimp only [δ]
    field_simp [ne_of_gt E.ρ_pos,ne_of_gt hη0] <;> ring
  exact ⟨T,U,by simpa only [hRatio] using hT,by simpa only [hRatio] using hU,hTR,hUR⟩

end Nuttall.DeficitI
