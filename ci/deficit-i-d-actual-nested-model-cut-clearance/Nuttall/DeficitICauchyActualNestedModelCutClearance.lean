import Nuttall.DeficitILensEndpointActualLift
import Nuttall.DeficitILensActualEndpointSupport

/-! Exact same-nested-chart K clearance for the native stopped model
support. The larger inward T is not replaced with the smaller Q.S.
Reuse the actual offcut-support lift already verified for these witnesses. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open AnalyticEndpointChart CurvedRoot RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open LensEndpointActualLift LensActualEndpointSupport

noncomputable section
set_option autoImplicit false

theorem d8ActualNestedEndpointModelSupport_disjoint_cut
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
      coverL (supportH p σ) (supportKappa σ) v^3= -(3/4:ℂ)*supportPhase p σ v)
    {ρ c₁ C₁ start stop : ℝ}
    (bank : Bool) (hρ : 0<ρ) (hc₁ : 0<c₁) (hC₁ : 0<C₁) (hSmall : 2*c₁≤C₁)
    (hStart₀ : 0<start) (hStart : start≤C₁*ρ) (hStop : 2*(C₁*ρ)≤stop) (hEnd : stop≤S) :
    Disjoint (D.Z '' modelSupport ρ c₁ C₁ start stop bank) (curvedCut (p 1) (supportCut p X)) := by
  have hGuard := (modelSupport_connected_disk_guards bank hρ hc₁ hC₁ hSmall
    hStart₀ hStart hStop hEnd).1
  have hDepthV : S/((8/9:ℝ)*dlo)≤depth := by
    rw [div_eq_mul_inv,mul_comm S]
    exact hNested
  have hoff := (actual_offcut_support_lift hE hX hp hσ hS hdlo hmy hrLift
    hDepthB hDepthG hDepthV hDepthLift hGuard D G hChart hLocal).2.2
  apply Set.disjoint_left.mpr
  rintro _ ⟨l,hl,rfl⟩ hk
  exact (hoff l hl).1 hk

end
end Nuttall.DeficitI
