import Nuttall.DeficitIIFirstModeNativeSameChartContacts
import Nuttall.DeficitID10ActualNativeGeometryContour

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointAngles LensPhysicalOrientation LensGlobalBlend LensActualEndpointSupport
open RightStripBoundary LensEndpointActualLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

/-- Finite old-cut contacts of each physical native child.
The axis, radii, stops, graph labels and both recentered inverse
certificates are taken from the very same realized stop. -/
theorem firstMode_actual_native_old_cut_contacts
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : ρ ∈ Ioc 0 (min Q.ρmax (Q.my*(Q.S-Q.t₁)/(8*Q.V*(Q.C₁+1)))))
    (hMargin : ρ<Q.my*Q.S) (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁)
    (hSmall : 2*Q.c₁≤Q.C₁) :
    let G := J.contour
    let A := d10StoppedSource G.E G.N G.R
    ∀ i, ((A i).closedSource ∩ curvedCut (p 1) (supportCut p X)).Finite := by
  intro G A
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
    exact ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  have hMargin' (tip : Bool) : (G.E tip).ρ < Q.my*Q.S :=
    ((J.frame tip).radius).symm ▸ hMargin
  have hAxis (tip : Bool) (t : ℝ) (ht : t∈Icc 0 Q.S) :
      (G.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut (p 1) (supportCut p X) := by
    rw [hZ tip]
    exact (J.frame tip).axisCut t ht
  have hBand (tip right : Bool) :
      (if tip then J.stopU right else J.stopL right)∈Icc Q.lower Q.upper := by
    cases tip
    · exact Ioo_subset_Icc_self (J.stops right).1
    · exact Ioo_subset_Icc_self (J.stops right).2
  apply firstMode_native_old_cut_contacts_of_same_signed_charts
    G (supportCut p X) J.stopL J.stopU hρ D C hTip
    (fun tip => (hZ tip).trans (hD tip).symm) hρ' hMargin'
    (fun _ => hdhi) (fun _ => hC) hAxis J.contour.hOut G.R hSmall hBand
    (fun tip k => (J.frame tip).collarStop k)
  intro right
  dsimp only
  rw [hZ false,hZ true]
  exact J.labels right

end
end Nuttall.DeficitII
