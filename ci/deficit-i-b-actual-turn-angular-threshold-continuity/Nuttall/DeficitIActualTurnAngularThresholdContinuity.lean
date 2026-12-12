import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitILensTransitionArgAnchor

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles
noncomputable section

/-- Exact fixed-chart continuity of both comparison functions used
by the stopped exterior H selector. This includes radial endpoints
of the true turn annulus; no transversal crossing is assumed. -/
theorem actual_turn_angular_thresholds_continuousAt
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (D : Chart Q A F F₁ F₂ Z Z₁ σ)
    {ρ : ℝ} (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) {z : ℂ}
    (hZ : z∈closedBall A Q.R) (hSlit : F z∈Complex.slitPlane)
    (hNorm : ‖F z‖∈Icc (Q.C₁*ρ) (2*(Q.C₁*ρ))) :
    ContinuousAt (fun v : ℂ => (F v).arg) z ∧
      ContinuousAt (fun v : ℂ => lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (‖F v‖^2)) z := by
  have hFc : ContinuousAt F z := (D.forward z hZ).1.continuousAt
  have hArg : ContinuousAt Complex.arg (F z) := Complex.continuousAt_arg hSlit
  have hArgF : ContinuousAt (Complex.arg ∘ F) z := hArg.comp hFc
  have hC : 0<Q.C₁ := Q.c₁_pos.trans_le (by linarith only [hSmall,Q.c₁_pos])
  have hB : LensTransitionRange ρ Q.c₁ Q.C₁ ‖F z‖ :=
    ⟨hρ,Q.c₁_pos,hC,hSmall,hNorm.1,hNorm.2⟩
  have hθ : ContinuousAt (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (‖F z‖^2) := by
    have hα := (lensAlpha_jet hB).1.continuousAt
    have hS : ContinuousAt Real.sqrt (‖F z‖^2) := Real.continuous_sqrt.continuousAt
    have hα' : ContinuousAt (lensAlpha ρ Q.c₁ Q.C₁) (Real.sqrt (‖F z‖^2)) := by
      rwa [Real.sqrt_sq (norm_nonneg _)]
    have hc : ContinuousAt (lensAlpha ρ Q.c₁ Q.C₁ ∘ Real.sqrt) (‖F z‖^2) :=
      hα'.comp hS
    exact continuousAt_const.sub hc
  have hN : ContinuousAt (fun v : ℂ => ‖F v‖^2) z := hFc.norm.pow 2
  exact ⟨hArgF,ContinuousAt.comp (f := fun v : ℂ => ‖F v‖^2) hθ hN⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_turn_angular_thresholds_continuousAt
