import Nuttall.DeficitIIFirstModeParentHorizontalFibres
import Nuttall.DeficitIActualCanonicalObliqueCollarFinitePullback

namespace Nuttall.DeficitI
open Complex Set LensCommonCollar RightStripBoundary LensEndpointActualLift LensHorizontalOverlap
open LensPhysicalOrientation EndpointPositivity AnalyticEndpointChart TruncatedDeformation
noncomputable section

private theorem moveCanonicalAnchor {A B : ℂ} {F G : ℂ→ℂ} {r s dlo dhi K : ℝ}
    (hA : A=B) (hF : F=G) (D : PhysicalEndpointInverseCertificate A F r s dlo dhi K) :
    ∃ D' : PhysicalEndpointInverseCertificate B G r s dlo dhi K, D'.Z=D.Z := by
  subst B
  subst G
  exact ⟨D,rfl⟩

/-- The oblique Airy heights have a nonconstant anchor on the very
same selected analytic frames; no additional slope premise is needed. -/
theorem D10ActualNativeGeometry.oblique_height_nonconstant_anchor
    {Q : Scales} {dlo dhi X ρ R₀ speed count C E₀ : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hE₀ : 0 ≤ E₀) (hp : p ∈ saddleParamDomain C E₀) (hε : 0 < p 6) :
    ∀ (tip k : Bool), ∃ t : ℝ, t ∈ Ioo (-(J.frame tip).E.chart.R) (J.frame tip).E.chart.R ∧
      ((J.frame tip).E.chart.velocity k t).im ≠ 0 := by
  let E := J.contour.E
  have hCenterU : (E true).chart.tip=endpointPoint (p 0) (p 1) 1 := by
    change (J.frame true).E.chart.tip = endpointPoint (p 0) (p 1) 1
    rw [(J.frame true).center]
    apply Complex.ext <;>
      simp [endpointPoint,d8CircleCenter,cauchyD8CircleCenter,Complex.mul_re,Complex.mul_im]
  have hCenterL : (E false).chart.tip=endpointPoint (p 0) (p 1) (-1) := by
    change (J.frame false).E.chart.tip = endpointPoint (p 0) (p 1) (-1)
    rw [(J.frame false).center]
    apply Complex.ext <;>
      simp [endpointPoint,d8CircleCenter,cauchyD8CircleCenter,Complex.mul_re,Complex.mul_im]
  let κ := (Real.pi:ℂ)*I
  have hFU : d10FrameChart p true = chartL (supportH p 1) κ := by
    simp [d10FrameChart,supportChart,supportKappa,sideSign,κ]
  have hFL : d10FrameChart p false = chartL (supportH p (-1)) (-κ) := by
    simp [d10FrameChart,supportChart,supportKappa,sideSign,κ]
  obtain ⟨U,hU⟩ := moveCanonicalAnchor hCenterU hFU (J.frame true).D
  obtain ⟨L,hL⟩ := moveCanonicalAnchor hCenterL hFL (J.frame false).D
  have hR : 0<Q.R := (mul_pos Q.V_pos (Q.t₀_pos.trans Q.t₀_lt_t₁)).trans Q.physical_clearance
  have hS : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have DP := (saddleParamDomain_inputs hE₀ hp).1
  have hs := actual_canonical_oblique_collars_nonhorizontal_seed E DP.a_nonneg DP.b_pos DP.u_pos
    DP.h_pos.le DP.R_pos hε hS hS hR hCenterU U L
    ((J.frame true).Z_eq.trans hU.symm) ((J.frame false).Z_eq.trans hL.symm)
  intro tip k
  have h : ∃ t : ℝ, t ∈ Ioo (-(E tip).chart.R) (E tip).chart.R ∧
      ((E tip).chart.velocity k t).im ≠ 0 := by
    simpa only [(E tip).side] using hs tip k
  simpa only [E,D10ActualNativeGeometry.contour] using h

end
end Nuttall.DeficitI
