import Nuttall.DeficitID10RetainedInverseSlitAndAnalytic

/-! The strict outward scalar guard of the actual paired scales
also controls the two literal retained inverse tangents of J. The
original radius cap was chosen before the rank; it is not shrunk
after a point is realized. -/
namespace Nuttall.DeficitI

open Complex Metric Set Filter EndpointPositivity LensCommonCollar LensHorizontalOverlap
open LensEndpointActualLift RightStripBoundary RightStripGlobalGraph
open scoped Topology

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 2200000 in
/-- Both actual chart velocities at zero obey the same positive
horizontal bound; equality of inverse values near zero transports
that bound to the literal retained derivatives. The strict
quadratic-curvature guard uses only the existing global radius cap. -/
theorem D10ActualNativeGeometry.outward_velocity_and_curvature_of_outerScales
    {C E₀ X rExtra ρ R₀ speed count : ℝ} {p : PhaseParameterVector} {circle : Bool→ℝ}
    (S : D10ActualOuterScales C E₀ X rExtra)
    (hp : p ∈ saddleParamDomain C E₀) (hρ₀ : 0 ≤ ρ) (hρS : ρ < S.rFix)
    (J : D10ActualNativeGeometry S.Q S.dlo S.dhi X ρ R₀ speed count p circle) :
    let μ := S.mx/S.Q.V
    0 < μ ∧ S.Q.K*(2*ρ) < μ/S.Q.V ∧
      ∀ tip : Bool, μ*‖(J.frame tip).D.Z₁ 0‖ ≤ (-(J.frame tip).D.Z₁ 0).re := by
  intro μ
  have hDisk : 0 < S.Q.S := S.Q.t₀_pos.trans (S.Q.t₀_lt_t₁.trans S.Q.t₁_lt_S)
  have hAt (tip : Bool) :
      0 < μ ∧ S.Q.K*(2*ρ) < μ/S.Q.V ∧
      μ*‖(J.frame tip).D.Z₁ 0‖ ≤ (-(J.frame tip).D.Z₁ 0).re := by
    have hSign : sideSign tip = 1 ∨ sideSign tip = -1 := by
      cases tip <;> simp [sideSign]
    obtain ⟨D,_,_,Ray,_,_,_⟩ := S.charts hp (sideSign tip) hSign
    have hOut : ρ < actualStoppedOutwardAxisRadius S.mx S.Q.V S.Q.K :=
      hρS.trans_le (by simpa only [if_pos Ray.x_pos] using S.cap_outward)
    obtain ⟨hμ,hVel,hCurv⟩ := actual_stopped_outward_axis_from_inward_velocity
      Ray S.Q.K_nonneg hρ₀ hOut
    have hCenter : (J.frame tip).E.chart.tip = supportTip p (sideSign tip) := by
      rw [(J.frame tip).center]
      cases tip <;> simp [supportTip,endpointPoint,d8CircleCenter,cauchyD8CircleCenter,sideSign]
    have hEq := PhysicalEndpointInverseCertificate.eqOn_at_equal_center (J.frame tip).D D hCenter
    have hEv : (J.frame tip).D.Z =ᶠ[𝓝 (0:ℂ)] D.Z := by
      filter_upwards [ball_mem_nhds (0:ℂ) hDisk] with z hz
      exact hEq (ball_subset_closedBall hz)
    have hZero : (0:ℂ) ∈ closedBall (0:ℂ) S.Q.S := mem_closedBall_self hDisk.le
    have hJ' := ((J.frame tip).D.first 0 hZero).1.congr_of_eventuallyEq hEv.symm
    have hDer : (J.frame tip).D.Z₁ 0 = D.Z₁ 0 :=
      hJ'.deriv.symm.trans (D.first 0 hZero).1.deriv
    exact ⟨hμ,hCurv,by simpa only [hDer] using hVel⟩
  exact ⟨(hAt true).1,(hAt true).2.1,fun tip => (hAt tip).2.2⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.outward_velocity_and_curvature_of_outerScales
