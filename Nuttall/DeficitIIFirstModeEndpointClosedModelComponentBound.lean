import Nuttall.DeficitIIFirstModeEndpointClosedModelRawAnalytic
import Mathlib.Topology.Order.Compact

namespace Nuttall.DeficitII
open Complex Set Metric MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound
open LensActualEndpointSupport
noncomputable section
set_option autoImplicit false

/-- Both raw angular branches are analytic on the entire closed model
image at the physical band stop, including its endpoint heights. -/
theorem firstMode_endpoint_closed_model_component_norm_bound
    {Q : Scales} {A : ℂ} {Lc F F₁ F₂ : ℂ → ℂ}
    {dlo dhi : ℝ} (tip : Bool) (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ (if tip then 1 else -1))
    {a b u h R lam d ε ρ M Xr L η B K rExit rEnd : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t ∈ Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (side : Bool)
    (hρ : ρ ∈ Ioc 0 (min Q.ρmax (Q.my*(Q.S-Q.t₁)/(8*Q.V*(Q.C₁+1))))) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hExit₀ : 0 < rExit)
    (hExit : rExit ≤ Q.C₁*ρ) (hEnd : rEnd ∈ Icc Q.lower Q.upper)
    (hTube : Q.V*(2*Q.C₁) < M)
    (hA : A = cartPoint a (if tip then b else -b)) (hb : 0 < b) (hDepth : Q.V*Q.S ≤ b)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (S : Set ℂ) (hS : IsCompact S)
    (hModel : S ⊆ D.Z '' modelSupport ρ Q.c₁ Q.C₁ rExit rEnd side)
    {q p : ℕ} (c : Fin p → ℂ) (ell : ℂ)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (tag : Option Bool) (k : Fin 2) :
    ∃ B₀ : ℝ, ∀ w ∈ S,
      ‖(firstModeLipRawRow q p a b u h R lam d ε χ c ell tag w).ofLp k‖ ≤ B₀ := by
  let f := fun z => ‖(firstModeLipRawRow q p a b u h R lam d ε χ c ell tag z).ofLp k‖
  have hc : ContinuousOn f S := by
    intro w hw
    exact (firstMode_endpoint_closed_model_both_raw_analytic tip D C HS
      hAxis side hρ hSmall hExit₀ hExit hEnd hTube hA hb hDepth hEnds
      (hModel hw) c ell hd hu hI tag k).continuousAt.norm.continuousWithinAt
  obtain ⟨B₀,hB⟩ := (hS.image_of_continuousOn hc).bddAbove
  exact ⟨B₀,fun w hw => hB ⟨w,hw,rfl⟩⟩

end
end Nuttall.DeficitII
