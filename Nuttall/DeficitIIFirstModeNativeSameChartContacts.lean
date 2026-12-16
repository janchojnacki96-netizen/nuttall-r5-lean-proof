import Nuttall.DeficitIIFirstModeNativeBandOldCutContacts
import Nuttall.DeficitIIFirstModeStoppedCircleSingletons

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointAngles LensPhysicalOrientation LensGlobalBlend LensActualEndpointSupport
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Old-cut contacts of the exact native cells are finite from one
pair of signed chart inverses. Neither old-cut bank clearance nor
circle singletons are assumed separately. -/
theorem firstMode_native_old_cut_contacts_of_same_signed_charts
    (stop : D10ActualStoppedContour)
    {ρ a b : ℝ} (χ : ℝ → ℝ) (stopL stopU : Bool → ℝ)
    (hρ : ρ ∈ Ioc 0 (min stop.Q.ρmax
      (stop.Q.my*(stop.Q.S-stop.Q.t₁)/(8*stop.Q.V*(stop.Q.C₁+1)))))
    {L F F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip : Bool, PhysicalEndpointInverseCertificate
      (cartPoint a (if tip then b else -b)) (L tip) stop.Q.R stop.Q.S (dlo tip) (dhi tip) stop.Q.K)
    (C : ∀ tip : Bool, Chart stop.Q (cartPoint a (if tip then b else -b))
      (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (if tip then 1 else -1))
    (hTip : ∀ tip : Bool, (stop.E tip).chart.tip = cartPoint a (if tip then b else -b))
    (hInverse : ∀ tip : Bool, (stop.E tip).chart.Z = (D tip).Z)
    (hρE : ∀ tip : Bool, (stop.E tip).ρ ∈ Ioc 0 stop.Q.ρmax)
    (hMargin : ∀ tip : Bool, (stop.E tip).ρ < stop.Q.my*stop.Q.S)
    (hdhi : ∀ tip : Bool, 0 < dhi tip) (hC : ∀ tip : Bool, 2*dhi tip ≤ stop.Q.C₁)
    (hAxis : ∀ tip t, t ∈ Icc 0 stop.Q.S → (stop.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hOut : ∀ tip : Bool, (stop.E tip).o = if tip then I else -I)
    (RR : D8StoppedArcRefinement stop.N)
    (hsmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hBand : ∀ tip right : Bool, (if tip then stopU right else stopL right) ∈
      Icc stop.Q.lower stop.Q.upper) :
    let q := stop.Q
    let E := stop.E
    let ZL := (E false).chart.Z
    let ZU := (E true).chart.Z
    let ω := d8AxisFixedWidth q
    let yL := (ZL (-(q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn ZU) (-(q.t₀:ℂ))).im
    let lL := yL+ω
    let rL := yL+4*ω
    let lU := yU+ω
    let rU := yU+4*ω
    let gL := fun right => joinedPhysical lL rL (yL+2*ω) ω ρ right χ
      (d8ActualOldHorizontalBank q ZL false right ρ)
    let gU := fun right y => joinedPhysical lU rU (yU+2*ω) ω ρ right (fun u => χ (-u))
      (fun u => d8ActualOldHorizontalBank q ZU true right ρ (-u)) (-y)
    (∀ tip k, ((E tip).collar k).stop = q.C₁*ρ) →
    (∀ right, D8StoppedLipLabelCarriers (stop.N right) ZL ZU ρ q.c₁ q.C₁
      (stopL right) (stopU right) (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (fun y => χ y+sideSign right*ρ) (gU right) lL rL (-rU) (-lU)) →
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E stop.N RR)
    ∀ i, ((A i).closedSource ∩ curvedCut b χ).Finite := by
  intro q E ZL ZU ω yL yU lL rL lU rU gL gU hStop hLabel A i
  have CU : Chart stop.Q (stop.E true).chart.tip (F true) (F₁ true) (F₂ true)
      (stop.E true).chart.Z (D true).Z₁ 1 := by
    rw [hTip true,hInverse true]
    exact C true
  have CL : Chart stop.Q (stop.E false).chart.tip (F false) (F₁ false) (F₂ false)
      (stop.E false).chart.Z (D false).Z₁ (-1) := by
    rw [hTip false,hInverse false]
    exact C false
  have hCircle := firstMode_stopped_circle_singletons_of_signed_axes stop.Q stop.E
    D C hTip hInverse hρE hMargin hdhi hC hAxis
  exact firstMode_native_old_cut_contacts_of_band_stops stop CU CL χ stopL stopU
    hρ (hTip true) (hTip false) hAxis hOut hCircle RR hsmall hBand hStop hLabel i

end
end Nuttall.DeficitII
