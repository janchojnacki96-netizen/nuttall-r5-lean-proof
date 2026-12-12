import Nuttall.DeficitILensEndpointActualLift

/-! Same-Q nested physical slit-box exclusion for the actual phase cut.
Supply the input to the previously verified full-bank off-K theorem,
without reproving its stopped-lip and middle geometry. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open AnalyticEndpointChart CurvedRoot RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open LensEndpointActualLift

noncomputable section
set_option autoImplicit false

theorem d8ActualNestedEndpoint_slitBox_off_K
    {C E X σ r S dlo dhi K T mx my Acc depth rLift : ℝ} {p : PhaseParameterVector}
    (hE : 0≤E) (hX : RightAnchor C E X) (hp : p∈saddleParamDomain C E)
    (hσ : σ=1 ∨ σ= -1) (hS : 0<S) (hdlo : 0<dlo) (hmy : 0<my) (hrLift : 0<rLift)
    (hDepthB : depth≤p 1) (hDepthG : depth≤my*(T/2))
    (hNested : ((8/9:ℝ)*dlo)⁻¹*S≤depth)
    (hDepthLift : depth≤rLift^2/(2*(1+((8/9:ℝ)*dlo)⁻¹/my)))
    (D : PhysicalEndpointInverseCertificate (supportTip p σ) (supportChart p σ) r S dlo dhi K)
    (G : PhysicalInwardGraphCertificate
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      (supportTip p σ) σ T mx my ((8/9:ℝ)*dlo)⁻¹ Acc)
    (hChart : ∀ y∈Icc 0 (my*(T/2)),
      supportChart p σ (D.Z (-(G.index y:ℂ))-supportTip p σ)= -(G.index y:ℂ))
    (hLocal : ∀ v∈ball (0:ℂ) rLift, AnalyticAt ℂ (supportPhase p σ) v ∧
      coverL (supportH p σ) (supportKappa σ) v^3= -(3/4:ℂ)*supportPhase p σ v) :
    ∀ l∈closedBall (0:ℂ) S, l∈Complex.slitPlane →
      D.Z l∉curvedCut (p 1) (supportCut p X) := by
  have hDepthV : S/((8/9:ℝ)*dlo)≤depth := by
    rw [div_eq_mul_inv,mul_comm S]
    exact hNested
  let P := closedBall (0:ℂ) S ∩ Complex.slitPlane
  have hGuard : P ⊆ closedBall (0:ℂ) S ∩ Complex.slitPlane := fun _ h => h
  have hoff := (actual_offcut_support_lift hE hX hp hσ hS hdlo hmy hrLift
    hDepthB hDepthG hDepthV hDepthLift hGuard D G hChart hLocal).2.2
  exact fun l hl hSlit => (hoff l ⟨hl,hSlit⟩).1

end
end Nuttall.DeficitI
