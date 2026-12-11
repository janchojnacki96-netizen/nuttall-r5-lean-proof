import Nuttall.DeficitICauchyActualSeparatedRadialNativeBlocks
import Nuttall.DeficitICauchyActualEndpointMiddleIncidences

/-! The actual early angular turn and every actual middle child
are quantitatively opposite in height. This is a strict height
budget for the compact turn, not a statement about the parallel
continuation through a touching graph seam. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap

noncomputable section

namespace Nuttall.DeficitI

set_option maxHeartbeats 800000 in
theorem d8ActualTurn_middleNativeCells_blocks
    {q : Scales} {O : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {ξ ρ b δ lo hi K : ℝ}
    (D : Chart q O F F₁ F₂ Z Z₁ ξ) (bank : Bool) (G : ℝ → ℝ)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hTip : O.im = b ∨ O.im = -b)
    (hBand : Icc lo hi ⊆ Icc (-b+δ) (b-δ))
    (hScale : q.V*(2*(q.C₁*ρ))+ρ ≤ δ)
    {A B : CauchyAnalyticSource} {γ v μ w : ℝ → ℂ} {L M a a' κ κ' ℓ m : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ ℓ)
    (H : CauchyNativeParentArcCell B μ w M a' κ' m)
    (hA : A.closedSource ⊆ Z '' (lensTransition ρ q.c₁ q.C₁ bank '' Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    (hB : B.closedSource ⊆ graphPoint G '' Icc lo hi)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hK : 1 ≤ K) (hℓ : ℓ ≤ K*ρ) (hm : m ≤ ρ) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ K/(2*Real.pi) ∧ ‖U‖ ≤ K/(2*Real.pi) ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U := by
  have hGap₀ : ρ ≤ δ-q.V*(2*(q.C₁*ρ)) := by linarith only [hScale]
  have hCut : 2*(q.C₁*ρ) ≤ q.S := (q.transition_radius hρ).trans
    (by unfold Scales.lower; linarith only [q.t₀_pos,q.t₀_lt_t₁,q.t₁_lt_S])
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hm' : m ≤ K*ρ := hm.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hρ.1.le)
  have hGap : ∀ z ∈ A.closedSource, ∀ u ∈ B.closedSource, (1:ℝ)*ρ ≤ ‖z-u‖ := by
    intro z hz u hu
    obtain ⟨y,hy,hyu⟩ := hB hu
    rw [one_mul,norm_sub_rev z u,← hyu]
    exact hGap₀.trans (d8ActualEarlyEndpoint_middle_gap D bank G hρ.1
      (start := 0) le_rfl hCut hTip hBand z (Or.inr (hA hz)) y hy)
  obtain ⟨T,U,hT,hU,hTR,hUR⟩ :=
    J.separatedBlocks_scale H hσ hτ hρ.1 hK₀ (by norm_num : (0:ℝ) < 1) hℓ hm' hGap
  exact ⟨T,U,by simpa only [mul_one] using hT,by simpa only [mul_one] using hU,hTR,hUR⟩

end Nuttall.DeficitI
