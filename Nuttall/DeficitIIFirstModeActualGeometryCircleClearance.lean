import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitIIFirstModeCircleAugmentedProbeClearance

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI CurvedRoot LensCommonCollar RightStripBoundary
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Directed native probe clearance is a geometric field of the
actual contour producer. No invertibility or boundary data is needed. -/
theorem firstMode_actual_native_geometry_probe_clearance
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (i : FirstModeArc J.contour) :
    let A := firstModeNativeSource J.contour i
    ∀ᵐ s ∂volume.restrict A.support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction) τ h i s ∉ J.contour.Sasm := by
  intro A
  filter_upwards [J.normal i] with s hs
  exact hs.2

/-- The actual native contour automatically supplies the clearance
premise of the singleton-cut circle theorem. The same directed probes
avoid the augmented carrier without any moment determinant assumption. -/
theorem firstMode_actual_native_geometry_circle_augmented_clearance
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    {L : Bool → ℂ → ℂ} {r S dl dh K : Bool → ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (J.contour.E t).chart.tip
      (L t) (r t) (S t) (dl t) (dh t) (K t))
    {b : ℝ} {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hFrames : Disjoint (J.contour.E true).closedEnvelope (J.contour.E false).closedEnvelope)
    (hdhi : ∀ t, 0 < dh t) (hC : ∀ t, 2*dh t ≤ Q.C₁)
    (hClip : ∀ t, Q.C₁*(J.contour.E t).ρ ≤ S t)
    (hRad : ∀ bank t z, z∈d8StoppedNativeBankCarrier J.contour.E J.contour.N bank →
      (J.contour.E t).ρ ≤ ‖z-(J.contour.E t).chart.tip‖)
    (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents J.contour.E J.contour.N J.contour.R
      (Sum.inl (tip,.inl cell))).count)
    (hOne : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(J.contour.E tip).chart.tip‖=(J.contour.E tip).ρ}={z}) :
    let G := J.contour
    let i : FirstModeArc G := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource G i
    ∀ side : Bool, ∀ᵐ s ∂volume.restrict A.support, ∀ᶠ v in 𝓝[>] (0:ℝ),
      d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
        (if side then 1 else -1) v i s ∉
      ⋃ k, d8AugmentedHeightParentCarrier G.E G.N G.R D Q.C₁ b χ k := by
  intro G i A side
  have h := firstMode_circle_augmented_normal_probes_of_single_cut G D
    hχ hFrames hdhi hC hClip hRad tip cell child hOne circle
    (fun _ => d8StoppedLipParent_direction) (firstMode_actual_native_geometry_probe_clearance J i)
  filter_upwards [h] with s hs
  exact hs _ (by cases side <;> simp)

end
end Nuttall.DeficitII
