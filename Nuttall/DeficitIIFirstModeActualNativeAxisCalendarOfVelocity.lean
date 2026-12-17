import Nuttall.DeficitIIFirstModeNativeSameChartContacts
import Nuttall.DeficitID10ActualNativeAxisAndVerticalCalendarReceipts

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointAngles LensPhysicalOrientation LensGlobalBlend LensActualEndpointSupport
open RightStripBoundary LensEndpointActualLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

/-- Exact inside-disk old cut and absence of non-tip outward-vertical axis contacts, with the singleton circle contact produced by the same retained inverses. -/
theorem firstMode_actual_native_axis_calendar_of_velocity
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : ρ ∈ Ioc 0 Q.ρmax) (hMargin : ρ < Q.my*Q.S)
    (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁) (hCut : Q.C₁*ρ≤Q.S)
    (hb : 0<p 1) {μ : ℝ} (hμ : 0<μ) (hCurv : Q.K*(2*ρ)<μ/Q.V) :
    let G := J.contour
    let V := fun tip => (J.frame tip).D
    let χ := supportCut p X
    (χ (-(p 1))=p 0 ∧ χ (p 1)=p 0) →
    ContinuousOn χ (Icc (-(p 1)) (p 1)) →
    (∀ tip, μ*‖(V tip).Z₁ 0‖≤(-(V tip).Z₁ 0).re) →
    (∀ tip, curvedCut (p 1) χ ∩ Metric.ball (G.E tip).chart.tip (G.E tip).ρ =
      d8InternalAiryUnitAxis (V tip) (-1) Q.C₁ (G.E tip).ρ ∩ Metric.ball (G.E tip).chart.tip (G.E tip).ρ) ∧
    (∀ tip, ∀ t∈Ioc 0 (G.E tip).ρ,
      (G.E tip).chart.tip+(G.E tip).o*(t:ℂ) ∉
        d8InternalAirySectorInterfaces (V tip) Q.C₁ (G.E tip).ρ) := by
  intro G V χ hEnds hχ hVel
  let center := fun tip : Bool => cartPoint (p 0) (if tip then p 1 else -(p 1))
  have hTip (tip : Bool) : (G.E tip).chart.tip=center tip := by
    change (J.frame tip).E.chart.tip = _
    rw [(J.frame tip).center]
    cases tip <;> apply Complex.ext <;>
      simp [center,d8CircleCenter,cauchyD8CircleCenter,cartPoint,Complex.mul_re,Complex.mul_im]
  let D0 := fun tip => (J.frame tip).D
  let D : ∀ tip, PhysicalEndpointInverseCertificate (center tip) (d10FrameChart p tip)
      Q.R Q.S dlo dhi Q.K := fun tip => hTip tip ▸ D0 tip
  have moveZ {a b : ℂ} {F : ℂ → ℂ}
      (h : a=b) (U : PhysicalEndpointInverseCertificate a F Q.R Q.S dlo dhi Q.K) :
      ((h ▸ U : PhysicalEndpointInverseCertificate b F Q.R Q.S dlo dhi Q.K)).Z = U.Z := by
    cases h
    rfl
  have moveW {a b : ℂ} {F : ℂ → ℂ}
      (h : a=b) (U : PhysicalEndpointInverseCertificate a F Q.R Q.S dlo dhi Q.K) :
      ((h ▸ U : PhysicalEndpointInverseCertificate b F Q.R Q.S dlo dhi Q.K)).Z₁ = U.Z₁ := by
    cases h
    rfl
  have hD (tip : Bool) : (D tip).Z = (D0 tip).Z := moveZ (hTip tip) (D0 tip)
  have hW (tip : Bool) : (D tip).Z₁ = (D0 tip).Z₁ := moveW (hTip tip) (D0 tip)
  have hZ (tip : Bool) : (G.E tip).chart.Z = (D0 tip).Z := (J.frame tip).Z_eq
  have C (tip : Bool) : Chart Q (center tip)
      (d10FrameMap p tip (G.E tip).chart.tip) (d10FrameDeriv p tip (G.E tip).chart.tip)
      (d10FrameSecond p tip (G.E tip).chart.tip) (D tip).Z (D tip).Z₁ (if tip then 1 else -1) := by
    rw [hD tip,hW tip,← hTip tip]
    cases tip <;> exact (J.frame _).C
  have hρ' (tip : Bool) : (G.E tip).ρ ∈ Ioc 0 Q.ρmax := by
    rw [show (G.E tip).ρ=ρ from (J.frame tip).radius]
    exact ⟨hρ.1,hρ.2⟩
  have hMargin' (tip : Bool) : (G.E tip).ρ < Q.my*Q.S :=
    ((J.frame tip).radius).symm ▸ hMargin
  have hAxis (tip : Bool) (t : ℝ) (ht : t∈Icc 0 Q.S) :
      (G.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut (p 1) (supportCut p X) := by
    rw [hZ tip]
    exact (J.frame tip).axisCut t ht
  have hSingle₀ := firstMode_stopped_circle_singletons_of_signed_axes Q G.E D C hTip
    (fun tip => (hZ tip).trans (hD tip).symm) hρ' hMargin'
    (fun _ => hdhi) (fun _ => hC) hAxis
  have hSingle (tip : Bool) : ∃ v : ℂ,
      curvedCut (p 1) χ ∩ {z : ℂ | ‖z-(G.E tip).chart.tip‖=ρ} = {v} := by
    have hu := hSingle₀ tip
    rw [show (G.E tip).ρ=ρ from (J.frame tip).radius] at hu
    exact hu
  exact J.axis_and_short_vertical_calendar_receipts hρ.1 hR hS hdhi hC hCut hb hμ hCurv
    hEnds hχ hSingle hVel

end
end Nuttall.DeficitII
