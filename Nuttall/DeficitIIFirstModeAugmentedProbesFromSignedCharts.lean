import Nuttall.DeficitIIFirstModeAugmentedPhysicalProbes
import Nuttall.DeficitIIFirstModeNativeSameChartContacts

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointAngles LensPhysicalOrientation LensGlobalBlend LensActualEndpointSupport
open scoped Topology
noncomputable section

set_option maxHeartbeats 4500000 in
/-- The extra cut contact condition of the augmented probe transfer
is supplied from the literal signed-chart geometry, not assumed. -/
theorem firstMode_actual_augmented_probes_of_signed_charts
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
    (hsmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hBand : ∀ tip right : Bool, (if tip then stopU right else stopL right) ∈
      Icc stop.Q.lower stop.Q.upper)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hFrames : Disjoint (stop.E true).closedEnvelope (stop.E false).closedEnvelope)
    (hCut : ∀ tip, stop.Q.C₁*(stop.E tip).ρ ≤ stop.Q.S)
    (hRadius : ∀ bank tip z, z∈d8StoppedNativeBankCarrier stop.E stop.N bank →
      (stop.E tip).ρ≤‖z-(stop.E tip).chart.tip‖)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hMiss : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource stop.E stop.N stop.R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉ stop.Sasm) :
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
    let Dc (tip : Bool) : PhysicalEndpointInverseCertificate (stop.E tip).chart.tip (L tip)
        stop.Q.R stop.Q.S (dlo tip) (dhi tip) stop.Q.K := (hTip tip).symm ▸ D tip
    ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource stop.E stop.N stop.R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉
          ⋃ t, d8AugmentedHeightParentCarrier stop.E stop.N stop.R Dc stop.Q.C₁ b χ t := by
  intro q E ZL ZU ω yL yU lL rL lU rU gL gU hStop hLabel Dc
  have hK := firstMode_native_old_cut_contacts_of_same_signed_charts stop χ stopL stopU
    hρ D C hTip hInverse hρE hMargin hdhi hC hAxis hOut stop.R hsmall hBand hStop hLabel
  exact firstMode_actual_augmented_normal_probes stop Dc hχ hFrames hdhi hC hCut hRadius
    hK circle kind hMiss

end
end Nuttall.DeficitII
