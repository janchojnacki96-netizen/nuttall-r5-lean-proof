import Nuttall.DeficitICauchyEndpointAngularProfile
import Nuttall.DeficitIActualNativeTurnAngularLabelPersistence

namespace Nuttall.DeficitI
open Complex Set Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation
open scoped Topology
noncomputable section

/-- Exact common profile threshold is continuous on each regular
open radial piece of the same endpoint chart. The two junction
radii are separate native event marks, not substituted by a
smoothness assertion at an omitted point. -/
theorem actual_stopped_endpoint_profile_threshold_continuousAt
    {Q : Scales} {ρ : ℝ} (hρ : 0 < ρ) (hSmall : 2*Q.c₁≤Q.C₁)
    (F : ℂ → ℂ) {w : ℂ} (hF : ContinuousAt F w)
    (hCore : ‖F w‖ ≠ Q.C₁*ρ) (hEnd : ‖F w‖ ≠ 2*(Q.C₁*ρ)) :
    ContinuousAt (fun z : ℂ => lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (‖F z‖^2)) w := by
  have hC : 0 < Q.C₁ := by linarith only [hSmall,Q.c₁_pos]
  have hd := mul_pos hC hρ
  let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
  let g := fun z : ℂ => θ (‖F z‖^2)
  change ContinuousAt g w
  rcases lt_or_gt_of_ne hCore with hSmallR|hLargeR
  · have hEvt : ∀ᶠ z : ℂ in 𝓝 w, ‖F z‖ < Q.C₁*ρ :=
      hF.norm.eventually (Iio_mem_nhds hSmallR)
    have hEq : (fun _ : ℂ => 2*Real.pi/3) =ᶠ[𝓝 w] g :=
      hEvt.mono (fun z hz => (lensTurnAngleAtSq_collar_core hd (norm_nonneg _) hz.le).symm)
    exact continuousAt_const.congr hEq
  · rcases lt_or_gt_of_ne hEnd with hTurn|hFar
    · have hRange : LensTransitionRange ρ Q.c₁ Q.C₁ ‖F w‖ :=
        ⟨hρ,Q.c₁_pos,hC,hSmall,hLargeR.le,hTurn.le⟩
      have hPos : 0<‖F w‖ := hd.trans hLargeR
      have hNorm : ‖lensTransition ρ Q.c₁ Q.C₁ (endpointLensUpper true true) ‖F w‖‖=‖F w‖ :=
        lensPoint_norm ‖F w‖ _ _ hPos.le
      have h := (actual_lensTransition_arg_anchor hRange true true).2.1
      rw [hNorm] at h
      have hU : ContinuousAt (fun z : ℂ => ‖F z‖^2) w := hF.norm.pow 2
      have hT : Tendsto θ (𝓝 (‖F w‖^2)) (𝓝 (θ (‖F w‖^2))) := h.tendsto
      have hUT : Tendsto (fun z : ℂ => ‖F z‖^2) (𝓝 w) (𝓝 (‖F w‖^2)) := hU.tendsto
      exact hT.comp hUT
    · have hF' : 0 < ‖F w‖ := hd.trans (by linarith only [hFar,hd])
      have hD : ContinuousAt (fun z : ℂ => Q.c₁*ρ/‖F z‖) w :=
        continuousAt_const.div hF.norm hF'.ne'
      have hA : ContinuousAt (fun z : ℂ => Real.arcsin (Q.c₁*ρ/‖F z‖)) w :=
        Real.continuous_arcsin.continuousAt.comp hD
      have hPi : ContinuousAt (fun z : ℂ => Real.pi-Real.arcsin (Q.c₁*ρ/‖F z‖)) w :=
        continuousAt_const.sub hA
      have hEvt : ∀ᶠ z : ℂ in 𝓝 w, 2*(Q.C₁*ρ)<‖F z‖ :=
        hF.norm.eventually (Ioi_mem_nhds hFar)
      have hEq : (fun z : ℂ => Real.pi-Real.arcsin (Q.c₁*ρ/‖F z‖)) =ᶠ[𝓝 w] g :=
        hEvt.mono (fun z hz => (lensTurnAngleAtSq_horizontal_end hd hz.le).symm)
      exact hPi.congr hEq

end
end Nuttall.DeficitI
