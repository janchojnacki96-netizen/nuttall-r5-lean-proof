import Nuttall.DeficitICauchyActualCommonParentContacts
import Nuttall.DeficitICauchyActualNativeRefinementConstructors

/-! Parent contacts and native anchor exclusions on the same actual
stopped contour. The exact terminal points, parents and refinements
are supplied, not chosen again. No representation or normal limit
is implied by the anchor exclusion. -/

noncomputable section

open Complex Set MeasureTheory Filter Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensActualEndpointSupport Nuttall.DeficitI.LensGlobalBlend
open scoped Topology

namespace Nuttall.DeficitI

set_option maxHeartbeats 1200000 in
theorem d8ActualStoppedContour_parentContacts_and_nativeAnchors
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ} {ρ dhi dlo b : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip.im = b) (hB : (E false).chart.tip.im = -b)
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hZU : (E true).chart.Z = U.Z) (hZL : (E false).chart.Z = L.Z)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hCollarU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hCollarL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hDepth : q.V*q.S ≤ b) (hρ : ρ ∈ Ioc 0 q.ρmax)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hCbig : 2*dhi ≤ q.C₁)
    (hρδ : ρ < q.my*q.t₀) (hClear : q.V*(2*(q.C₁*ρ)) < q.my*q.t₀)
    {χ : ℝ → ℝ}
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (L.Z (-(t:ℂ))).im = L.Z (-(t:ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (U.Z (-(t:ℂ))).im = U.Z (-(t:ℂ)))
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (Lip : Bool → Set ℂ)
    (hLip : ∀ right, Lip right =
      ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
        ⋃ i, (M right i).closedSource)) (stopL stopU : Bool → ℝ)
    (R : ∀ right j, CauchyPhysicalNativeArcRefinement (M right j)) :
    let w := d8AxisFixedWidth q
    let yL := (L.Z (-(q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn U.Z) (-(q.t₀:ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := fun right => d8ActualOldHorizontalBank q L.Z false right ρ
    let xU := fun right u => d8ActualOldHorizontalBank q U.Z true right ρ (-u)
    let gL := fun right => joinedPhysical lL rL aL w ρ right χ (xL right)
    let gU := fun right y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) (xU right) (-y)
    let c := fun right y => χ y+sideSign right*ρ
    (Icc lL (-lU) ⊆ Icc (-b+q.my*q.t₀) (b-q.my*q.t₀)) →
    (∀ right, D8StoppedLipLabelCarriers (M right) L.Z U.Z ρ q.c₁ q.C₁
      (stopL right) (stopU right) (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (c right) (gU right) lL rL (-rU) (-lU)) →
    (∀ right, stopL right ∈ Ioo q.lower q.upper ∧ 2*(q.C₁*ρ) < stopL right ∧
      L.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper false right) (stopL right)) =
        graphPoint (gL right) lL) →
    (∀ right, stopU right ∈ Ioo q.lower q.upper ∧ 2*(q.C₁*ρ) < stopU right ∧
      U.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper true right) (stopU right)) =
        graphPoint (gU right) (-lU)) →
    let P := d8StoppedContourSource E M
    let RR := CauchyPhysicalNativeCells.stoppedContourParents E M (fun right j => (R right j).cells)
    let A := CauchyPhysicalNativeCells.physicalSource RR
    ∃ N : Set ℂ, N.Finite ∧
      (∀ i j, i ≠ j → (P i).closedSource ∩ (P j).closedSource ⊆ N) ∧
      ∀ i j, i ≠ j → ∀ᵐ s ∂volume.restrict (A i).support,
        (A i).point s ∉ (A j).closedSource := by
  classical
  intro w yL yU lL aL rL lU aU rU xL xU gL gU c hBand hLabels hStopL hStopU P RR A
  obtain ⟨N,hN,hParent⟩ := d8ActualStoppedContour_has_finiteParentContacts E U L DU DL
    hA hB hoU hoL hLinU hLinL hZU hZL hρU hρL hCollarU hCollarL hDepth hρ
    hdlo hdhi hSmall hCbig hρδ hClear hχL hχU M Lip hLip stopL stopU hBand hLabels hStopL hStopU
  refine ⟨N,hN,hParent,?_⟩
  intro i j hij
  have hi := (A i).ae_closedSource_diff_finite_nodes (CauchyPhysicalNativeCells.contactNodes_finite RR hN)
    ((RR i.1).injective i.2)
  filter_upwards [hi] with s hs
  exact fun hj => hs.2
    (CauchyPhysicalNativeCells.physicalSources_inter_subset_nodes RR hParent hij ⟨hs.1,hj⟩)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedContour_parentContacts_and_nativeAnchors
