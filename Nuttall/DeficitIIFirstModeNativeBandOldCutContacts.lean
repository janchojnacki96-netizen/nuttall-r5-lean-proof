import Nuttall.DeficitIIFirstModeStoppedBanksBandClearance

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointAngles LensPhysicalOrientation LensGlobalBlend LensActualEndpointSupport
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Finiteness of old-cut contacts on the actual native refinement.
Only the circle singletons remain as contact inputs; the clearance of
both real stopped banks follows from the same common-band scales. -/
theorem firstMode_native_old_cut_contacts_of_band_stops
    (stop : D10ActualStoppedContour)
    {FU FU₁ FU₂ FL FL₁ FL₂ ZU₁ ZL₁ : ℂ → ℂ}
    (CU : Chart stop.Q (stop.E true).chart.tip FU FU₁ FU₂ (stop.E true).chart.Z ZU₁ 1)
    (CL : Chart stop.Q (stop.E false).chart.tip FL FL₁ FL₂ (stop.E false).chart.Z ZL₁ (-1))
    {ρ a b : ℝ} (χ : ℝ → ℝ) (stopL stopU : Bool → ℝ)
    (hρ : ρ ∈ Ioc 0 (min stop.Q.ρmax
      (stop.Q.my*(stop.Q.S-stop.Q.t₁)/(8*stop.Q.V*(stop.Q.C₁+1)))))
    (htipU : (stop.E true).chart.tip = cartPoint a b)
    (htipL : (stop.E false).chart.tip = cartPoint a (-b))
    (hAxis : ∀ tip t, t ∈ Icc 0 stop.Q.S → (stop.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hOut : ∀ tip : Bool, (stop.E tip).o = if tip then I else -I)
    (hCircle : ∀ tip, ∃ z : ℂ, curvedCut b χ ∩
      {w : ℂ | ‖w-(stop.E tip).chart.tip‖ = (stop.E tip).ρ} = {z})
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
  have ht : ∀ tip : Bool, (E tip).chart.tip.im = if tip then b else -b := by
    intro tip
    cases tip
    · change (stop.E false).chart.tip.im = -b
      rw [htipL,cartPoint_im]
    · change (stop.E true).chart.tip.im = b
      rw [htipU,cartPoint_im]
  have hB := firstMode_stopped_banks_disjoint_old_cut_of_band_stops stop CU CL χ stopL stopU
    hρ htipU htipL hAxis hsmall hBand hStop hLabel
  exact firstMode_native_old_cut_contacts_of_circle_singletons E stop.N RR ht hOut hCircle hB i

end
end Nuttall.DeficitII
