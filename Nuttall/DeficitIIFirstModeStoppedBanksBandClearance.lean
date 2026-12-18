import Nuttall.DeficitIIFirstModeEndpointModelBandClearance
import Nuttall.DeficitIIFirstModeEndpointCutInputsOfAxis

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar LensHorizontalOverlap LensEndpointAngles LensPhysicalOrientation
open LensGlobalBlend LensActualEndpointSupport
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Clear all actual stopped banks using the same two chart inverses,
with model stops in their common radial band. -/
theorem firstMode_stopped_banks_disjoint_old_cut_of_band_stops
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
    ∀ right, Disjoint (d8StoppedNativeBankCarrier E stop.N right) (curvedCut b χ) := by
  intro q E ZL ZU ω yL yU lL rL lU rU gL gU hStop hLabel right
  have hb : ρ ∈ Ioc 0 stop.Q.ρmax := ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  have hL := firstMode_old_cut_splice_anchor_of_axis ZL χ q.t₀_pos.le q.t₁_lt_S.le (hAxis false)
  have hU := firstMode_old_cut_splice_anchor_of_axis ZU χ q.t₀_pos.le q.t₁_lt_S.le (hAxis true)
  have hModel : ∀ tip right, let j := endpointLensUpper tip right
      Disjoint ((E tip).chart.Z '' modelSupport ρ q.c₁ q.C₁ ((E tip).collar j).start
        (if tip then stopU right else stopL right) j) (curvedCut b χ) := by
    intro tip bank j
    let A := (E tip).collar j
    have hexit : A.start ≤ q.C₁*ρ := A.regular.ordered.trans (le_of_eq (hStop tip j))
    cases tip
    · have C : Chart stop.Q (cartPoint a (-b)) FL FL₁ FL₂ (stop.E false).chart.Z ZL₁ (-1) := by
        simpa only [htipL] using CL
      exact firstMode_endpoint_model_disjoint_at_band_stop q false j C
        (hAxis false) hρ hsmall A.start_pos hexit (hBand false bank)
    · have C : Chart stop.Q (cartPoint a b) FU FU₁ FU₂ (stop.E true).chart.Z ZU₁ 1 := by
        simpa only [htipU] using CU
      exact firstMode_endpoint_model_disjoint_at_band_stop q true j C
        (hAxis true) hρ hsmall A.start_pos hexit (hBand true bank)
  exact firstMode_stopped_banks_disjoint_old_cut_of_signed_splices stop CU CL χ stopL stopU
    hb hL hU hStop hLabel hModel right

end
end Nuttall.DeficitII
