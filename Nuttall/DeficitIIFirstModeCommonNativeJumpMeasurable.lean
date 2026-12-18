import Nuttall.DeficitIIFirstModePhysicalLipsAvoidMarkedCutAE
import Nuttall.DeficitIIFirstModePhysicalNativeLipJumpMeasurable
import Nuttall.DeficitIIFirstModePhysicalNativeCircleJumpMeasurable

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LensEndpointActualLift RightStripBoundary EndpointPositivity SzegoLocalTubeBound
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000 in
/-- Assemble the measurable jump on every original source. Both types of
finite lips use the same physical tube and calendar. The circle and ray
inputs refer to the identical physical jump, not separate matrices. -/
theorem firstMode_common_native_jump_measurable_of_actual_lips
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (S : TempoA16Saddle e lam)
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count par circle)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (hTip : (J.contour.E true).chart.tip = endpointPoint S.a S.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hU : (J.frame true).D.Z = U.Z) (hL : (J.frame false).D.Z = L.Z)
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi)
    (marks : Finset ℝ) (h0 : (0:ℝ) ∈ marks)
    (q : ℕ) {u h R lam₁ d ε Xr L₀ η B K₀ r : ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData (par 0) (par 1) Xr L₀ η B K₀ (supportCut par X)
      (deriv (supportCut par X)) (firstModeLog d)
      (physicalCutTube (curvedCut (par 1) (supportCut par X)) r) (firstModeLogDomain d) W)
    (hu : 0 < u) (hd : 0 < d) :
    let G := J.contour
    let A := d10StoppedSource G.E G.N G.R
    let K := curvedCut (par 1) (supportCut par X)
    let Δ := firstModePhysicalNativeJumpFamily G q (par 0) (par 1) u h R lam₁ d ε
      (supportCut par X) circle
    let μ := fun i => (volume : Measure ℝ).restrict (A i).support
    (∀ i z, z ∈ (A i).closedSource → z ∈ K → z.im ∈ marks) →
    (∀ i, ∀ᵐ s ∂(volume : Measure ℝ).restrict (c59LipSupport G i),
      (A i).point s ∈ physicalCutTube K r) →
    (∀ i tip cell, i.1 = Sum.inl (tip,Sum.inl cell) → AEStronglyMeasurable (Δ i) (μ i)) →
    (∀ i tip, i.1 = Sum.inl (tip,Sum.inr none) → AEStronglyMeasurable (Δ i) (μ i)) →
    ∀ i, AEStronglyMeasurable (Δ i) (μ i) := by
  intro G A K Δ μ hOld hTube hCircle hRay
  have hAway := firstMode_actual_native_lips_ae_avoid_old_cut_and_real S J U L
    he heSmall hbudget hTip hsu hsl hrl hU hL hρ hSmall hdlo hdhi marks h0 hOld
  have hLips (i : D8StoppedArcIndex G.E G.N G.R) :
      AEStronglyMeasurable (Δ i) ((volume : Measure ℝ).restrict (c59LipSupport G i)) := by
    apply firstMode_physical_native_lip_jump_measurable_of_tube G HS hu hd circle i
    filter_upwards [hTube i,hAway i] with s hT hA
    exact ⟨hT,hA⟩
  intro i
  rcases i with ⟨parent,child⟩
  rcases parent with ⟨tip,piece⟩|⟨bank,lip⟩
  · rcases piece with cell|op
    · exact hCircle _ tip cell rfl
    · cases op with
      | none => exact hRay _ tip rfl
      | some collar => exact hLips ⟨Sum.inl (tip,Sum.inr (some collar)),child⟩
  · exact hLips ⟨Sum.inr (bank,lip),child⟩

end
end Nuttall.DeficitII
