import Nuttall.DeficitIIFirstModeEndpointWholeModelTube

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound
open LensActualEndpointSupport
noncomputable section
set_option autoImplicit false

/-- On the same physical endpoint support, avoiding the curved cut is
enough for both the original-source and logarithm-domain admissions. -/
theorem firstMode_endpoint_model_image_analytic_guards
    {Q : Scales} {A w : ℂ} {Lc F F₁ F₂ : ℂ → ℂ}
    {σ dlo dhi : ℝ} (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ σ)
    {a b d ρ M Xr L η B K rExit rEnd : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t ∈ Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (side : Bool) (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hExit₀ : 0 < rExit)
    (hExit : rExit ≤ Q.C₁*ρ) (hEnd : 2*(Q.C₁*ρ) ≤ rEnd) (hDisk : rEnd ≤ Q.S)
    (hTube : Q.V*(2*Q.C₁) < M)
    (hA : A = cartPoint a (σ*b)) (hb : 0 < b) (hDepth : Q.V*Q.S ≤ b)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hw : w ∈ D.Z '' modelSupport ρ Q.c₁ Q.C₁ rExit rEnd side)
    (hK : w ∉ curvedCut b χ) :
    w ∉ range (physicalMomentPoint a b χ) ∧ w ∈ firstModeLogDomain d := by
  obtain ⟨l,hl,rfl⟩ := hw
  exact ⟨C.modelSupport_off_original_mellin_source side hA hb hDepth hρ hSmall
      hExit₀ hExit hEnd hDisk hEnds hl hK,
    firstMode_endpoint_modelSupport_logDomain_of_transverse_atlas D C HS hAxis side
      hρ hSmall hExit₀ hExit hEnd hDisk hTube hl⟩

end
end Nuttall.DeficitII
