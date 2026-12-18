import Nuttall.DeficitID10ActualNativeGeometry
import Nuttall.DeficitILensActualFullSlitDiskPhase

/-! The retained stopped frame has the very same inverse as the
canonical forward chart throughout the common closed model disk.
Use that pointwise uniqueness to transport the real off-cut
statement (not merely phase values). No contour is reselected. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open scoped Topology
open LensCommonCollar LensEndpointActualLift LensHorizontalOverlap
open AnalyticEndpointChart EndpointPositivity TruncatedDeformation CurvedRoot
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhaseGraphSlope LowerEndpointGraph

noncomputable section
set_option autoImplicit false

/-- Inverse certificates for the same forward chart at equal centers
have literally equal values on the common closed model disk. This uses
only the left inverse of the retained chart and the right inverse of
the canonical chart. -/
theorem PhysicalEndpointInverseCertificate.eqOn_at_equal_center
    {A A' : ℂ} {L : ℂ→ℂ} {R S dlo dhi K dlo' dhi' K' : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (D' : PhysicalEndpointInverseCertificate A' L R S dlo' dhi' K')
    (hA : A=A') :
    EqOn D.Z D'.Z (closedBall (0:ℂ) S) := by
  subst A'
  intro l hl
  obtain ⟨hNear,hForward⟩ := D'.right l hl
  have hCoordinate : L (D'.Z l-A) ∈ closedBall (0:ℂ) S := by
    rwa [hForward]
  simpa only [hForward] using D.left (D'.Z l) (ball_subset_closedBall hNear) hCoordinate

/-- The analytic forward model on the open disk follows from the
literal forward derivatives of this chart. The derivative certificate
is on its translated closed disk, so every point of the open ball
has a neighborhood of complex differentiability. -/
theorem LensCommonCollar.Chart.centered_analyticOnNhd
    {Q : Scales} {A : ℂ} {L F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (H : Chart Q A (fun w => L (w-A)) F₁ F₂ Z Z₁ σ) :
    AnalyticOnNhd ℂ L (ball (0:ℂ) Q.R) := by
  intro z hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [isOpen_ball.mem_nhds hz] with x hx
  have hxNorm : ‖x‖ < Q.R := by
    simpa only [mem_ball,dist_zero_right] using hx
  have hxA : x+A ∈ closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right]
    exact hxNorm.le
  have hTrans : HasDerivAt (fun y : ℂ => y+A) 1 x := (hasDerivAt_id' x).add_const A
  have HH := (H.forward (x+A) hxA).1.comp x hTrans
  simpa only [Function.comp_def,add_sub_cancel_right,mul_one] using HH.differentiableAt

theorem D10ActualNativeGeometry.forwardChart_analyticOnNhd
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool→ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle) :
    ∀ tip : Bool, AnalyticOnNhd ℂ (d10FrameChart p tip) (ball (0:ℂ) Q.R) := by
  intro tip
  exact LensCommonCollar.Chart.centered_analyticOnNhd (J.frame tip).C

set_option maxHeartbeats 2500000 in
/-- Exact D574 off-cut field for the retained inverse. The auxiliary
canonical certificate comes from the same fixed paired scale, and
the equality of values transfers the full-slit result to J's existing
E/N/R. Neither a new frame nor a new phase is used. -/
theorem D10ActualNativeGeometry.slit_offCut_of_outerScales
    {C E₀ X rExtra ρ R₀ speed count : ℝ} {p : PhaseParameterVector} {circle : Bool→ℝ}
    (S : D10ActualOuterScales C E₀ X rExtra)
    (hE : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hp : p ∈ saddleParamDomain C E₀)
    (hρ : ρ ∈ Ioc 0 S.rFix)
    (J : D10ActualNativeGeometry S.Q S.dlo S.dhi X ρ R₀ speed count p circle) :
    ∀ (tip : Bool) l, l ∈ closedBall (0:ℂ) S.Q.S ∩ slitPlane →
      (J.frame tip).D.Z l ∉ curvedCut (p 1) (supportCut p X) := by
  intro tip l hl
  have hSign : sideSign tip = 1 ∨ sideSign tip = -1 := by
    cases tip <;> simp [sideSign]
  obtain ⟨D,DC,_,Ray,⟨G,hG⟩,hLocal,hQ⟩ := S.charts hp (sideSign tip) hSign
  have hb : endpointBMin C E₀ ≤ p 1 := by
    simpa [parameterLower] using hp.1.1 (1:Fin 7)
  have hGuard := S.pair_radius ρ ⟨hρ.1,hρ.2.trans S.cap_pair⟩
  have hSlit := actual_phase_on_full_slit_model_disk S.Q tip false hE hX hp hGuard.1
    S.dlo_pos S.rLift_pos S.C_small S.V_eq S.depth_lo (S.depth_box.trans hb)
    S.depth_inward S.t₁_lt_T S.depth_lift hGuard.2 D DC Ray G hG hLocal hQ
  have hCenter : (J.frame tip).E.chart.tip = supportTip p (sideSign tip) := by
    rw [(J.frame tip).center]
    cases tip <;> simp [supportTip,endpointPoint,d8CircleCenter,cauchyD8CircleCenter,sideSign]
  have hZ : (J.frame tip).D.Z l = D.Z l :=
    PhysicalEndpointInverseCertificate.eqOn_at_equal_center (J.frame tip).D D hCenter hl.1
  rw [hZ]
  exact (hSlit l hl).1

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.eqOn_at_equal_center
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.centered_analyticOnNhd
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.forwardChart_analyticOnNhd
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.slit_offCut_of_outerScales
