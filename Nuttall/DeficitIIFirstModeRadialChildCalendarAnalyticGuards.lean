import Nuttall.DeficitIIFirstModeEndpointModelImageAnalyticGuards
import Nuttall.DeficitIIFirstModeRadialChildPointModelSupport

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound
open LensActualEndpointSupport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- The literal radial inverse point has both analytic-domain guards:
the original curved-cut incidence is excluded by the very same calendar,
and the transverse budget gives the logarithm domain. -/
theorem firstMode_actual_radial_child_analytic_guards_of_calendar
    (G : D10ActualStoppedContour) (tip right par : Bool)
    {ρ rEnd rExitL rExitU : ℝ} (stop : Bool → Bool → ℝ)
    {gL c gU : ℝ → ℝ} {l r u v : ℝ}
    (N : D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU l r u v)
    (hL : stop false right ≤ rEnd) (hU : stop true right ≤ rEnd)
    (i : Fin (G.R right (.inl (tip,par))).cells.count) (s : ℝ)
    {Lc F F₁ F₂ : ℂ → ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip F F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hZ : (G.E tip).chart.Z = D.Z)
    {a b d M Xr L η B K : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t ∈ Icc 0 G.Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hρ : 0 < ρ) (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁)
    (hExit₀ : 0 < (if tip then rExitU else rExitL))
    (hExit : (if tip then rExitU else rExitL) ≤ G.Q.C₁*ρ)
    (hEnd : 2*(G.Q.C₁*ρ) ≤ rEnd) (hDisk : rEnd ≤ G.Q.S)
    (hTube : G.Q.V*(2*G.Q.C₁) < M)
    (hA : (G.E tip).chart.tip = cartPoint a (sideSign tip*b))
    (hb : 0 < b) (hDepth : G.Q.V*G.Q.S ≤ b) (hEnds : χ (-b)=a ∧ χ b=a)
    (marks : Set ℝ) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,par)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    s ∈ A.support →
    (∀ w ∈ A.closedSource, w ∈ curvedCut b χ → w.im ∈ marks) →
    (A.point s).im ∉ marks →
    A.point s ∉ range (physicalMomentPoint a b χ) ∧ A.point s ∈ firstModeLogDomain d := by
  intro j A hs hContacts hY
  have hw := firstMode_actual_radial_child_point_mem_model_support G tip right par (rExitL:=rExitL) (rExitU:=rExitU) stop N hL hU i s hs
  rw [hZ] at hw
  have hClosed : A.point s ∈ A.closedSource := subset_closure ⟨s,hs,rfl⟩
  have hK : A.point s ∉ curvedCut b χ := fun h => hY (hContacts _ hClosed h)
  exact firstMode_endpoint_model_image_analytic_guards D C HS hAxis (endpointLensUpper tip right)
    hρ hSmall hExit₀ hExit hEnd hDisk hTube hA hb hDepth hEnds hw hK

end
end Nuttall.DeficitII
