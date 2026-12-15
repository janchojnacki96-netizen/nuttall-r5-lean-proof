import Nuttall.DeficitILensEndpointOffCutSupport
import Nuttall.DeficitILensActualEndpointSupport

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalPhaseAdapter Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.LensActualEndpointSupport Nuttall.DeficitI.LensEndpointOffCutSupport
noncomputable section

/-- The three exact endpoint model pieces avoid the old cut on the
same signed inverse chart. The required depth depends only on the
end radius of the actual bank, not the full inverse disk. -/
theorem firstMode_endpoint_model_disjoint_old_cut_of_inward_collar
    {b σ r s dlo dhi K T mx my V Acc depth : ℝ}
    {ρ c₁ C₁ rExit rEnd : ℝ} {A : ℂ} {L : ℂ→ℂ} {χ : ℝ→ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    (G : PhysicalInwardGraphCertificate
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      A σ T mx my V Acc)
    (upper : Bool) (hσ : σ=1 ∨ σ= -1) (hAIm : A.im=σ*b)
    (hs : 0<s) (hden : 0<(8/9:ℝ)*dlo)
    (hDepthG : depth≤my*(T/2)) (hDepthV : rEnd/((8/9:ℝ)*dlo)≤depth)
    (hχ : ∀ y∈Icc 0 depth, G.X y=χ (A.im-σ*y))
    (hChart : ∀ y∈Icc 0 (my*(T/2)),
      L (D.Z (-(G.index y:ℂ))-A)= -(G.index y:ℂ))
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hsmall : 2*c₁≤C₁)
    (hExit₀ : 0<rExit) (hExit : rExit≤C₁*ρ) (hEnd : 2*(C₁*ρ)≤rEnd)
    (hDisk : rEnd≤s) :
    Disjoint (D.Z '' modelSupport ρ c₁ C₁ rExit rEnd upper) (curvedCut b χ) := by
  have hP := (modelSupport_connected_disk_guards upper hρ hc hC hsmall
    hExit₀ hExit hEnd (le_refl rEnd)).1
  apply Set.disjoint_left.mpr
  rintro z ⟨l,hl,rfl⟩ hz
  exact (actual_chart_support_avoids_cut_of_radius D G hσ hAIm hs hden
    hDepthG hDisk hDepthV hχ hChart hP l hl).1 hz

end
end Nuttall.DeficitII
