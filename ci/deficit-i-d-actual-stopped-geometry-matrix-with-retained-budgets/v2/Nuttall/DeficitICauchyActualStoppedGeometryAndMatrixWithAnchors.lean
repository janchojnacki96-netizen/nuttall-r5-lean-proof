import Nuttall.DeficitICauchyActualStoppedGeometryAndMatrixWithSeams
import Nuttall.DeficitICauchyActualStoppedNativeAnchors

/-! Keep both actual normal misses and actual native anchor exclusions
for the same stopped matrix source. The geometry and operator are
selected only once. The finite parent set is auxiliary; no H or
Cauchy representation is chosen or asserted. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend Nuttall.DeficitI.LensActualEndpointSupport
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds

namespace Nuttall.DeficitI

set_option maxHeartbeats 3000000 in
theorem d8ActualStoppedContour_nativeGeometryAndMatrixWithAnchorsAndBudgets
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    (UC : D8CentralNativeUniformData C E₀ X R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ} {ρ dhi dlo : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip = d8CircleCenter (p 0) (p 1) true)
    (hB : (E false).chart.tip = d8CircleCenter (p 0) (p 1) false)
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hCU : (E true).C = max 1 ((9/8 : ℝ)*‖U.Z₁ 0‖*q.C₁))
    (hCL : (E false).C = max 1 ((9/8 : ℝ)*‖L.Z₁ 0‖*q.C₁))
    (hZU : (E true).chart.Z = U.Z) (hZL : (E false).chart.Z = L.Z)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hCollarU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hCollarL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀:ℂ))).im)
    (hUpper : (U.Z (-(q.t₀:ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 (d8OperatorRhoMax q)) (hR : ρ ≤ R₀)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hCbig : 2*dhi ≤ q.C₁)
    (circle : Bool → ℝ) (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1) :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (L.Z (-(t:ℂ))).im = L.Z (-(t:ℂ))) →
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (U.Z (-(t:ℂ))).im = U.Z (-(t:ℂ))) →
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
    let G := fun right => d8LipMiddleAbscissa rL (-rU) (gL right) (c right) (gU right)
    (Icc lL (-lU) ⊆ Icc (-(p 1)+q.my*q.t₀) (p 1-q.my*q.t₀)) →
    let jL := endpointLensUpper false
    let jU := endpointLensUpper true
    let sL := fun right => ((E false).collar (jL right)).start
    let sU := fun right => ((E true).collar (jU right)).start
    let lower := fun right => L.Z ∘ lensTransition ρ q.c₁ q.C₁ (jL right)
    let upper := fun right => U.Z ∘ lensTransition ρ q.c₁ q.C₁ (jU right)
    let β := max (q.c₁/q.m) 1
    let Bvel := q.U/q.m
    let BP := Bvel+(2/w)*((1+β)*R₀)
    let KP := q.K*(1+Bvel^2)/q.m+(4/w)*(2*Bvel)+(15/w^2)*((1+β)*R₀)
    let BV := BP+1
    let TB := d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S+1
    let PB := q.S/2+(d8LensTurnSpeedCap dlo*q.S)*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S
    let SB := R₀+((BP+1)*(3*w))*max ((2*KP/(1:ℝ)^2)*R₀) 1
    let Vm : Option Bool → ℝ := fun k => if k = none then UC.speedCap else BV
    let C₀ := (54+4*TB)*R₀+4*(PB/q.C₁)+4*SB+2*UC.countCap
    let B₀ := d8ActualEntryCap q dlo dhi Vm
    ∃ (stopL stopU : Bool → ℝ) (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
      (R : ∀ right j, CauchyPhysicalNativeArcRefinement (M right j)) (N : Set ℂ),
      let Lip := fun right =>
        openedLipWalk (lower right) (graphPoint (G right)) (upper right)
          (sL right) (stopL right) lL (-lU) (sU right) (stopU right) ''
            Icc 0 ((stopL right-sL right)+((-lU)-lL)+(stopU right-sU right))
      let RR := d8StoppedArcParents E M R
      let A := CauchyPhysicalNativeCells.physicalSource RR
      let ε := d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction)
      let carrier := (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ right, Lip right)
      (∀ right, Lip right =
        ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
          ⋃ j, (M right j).closedSource)) ∧
      (∀ right, stopL right ∈ Ioo q.lower q.upper ∧ stopU right ∈ Ioo q.lower q.upper) ∧
      (∀ right, D8StoppedLipLabelCarriers (M right) L.Z U.Z ρ q.c₁ q.C₁ (stopL right) (stopU right)
        (jL right) (jU right) (gL right) (c right) (gU right) lL rL (-rU) (-lU)) ∧
      (∀ right,
        L.Z (lensHorizontal (q.c₁*ρ) (jL right) (stopL right)) = graphPoint (gL right) lL ∧
        U.Z (lensHorizontal (q.c₁*ρ) (jU right) (stopU right)) = graphPoint (gU right) (-lU)) ∧
      (CauchyPhysicalNativeCells.contactNodes RR N).Finite ∧
      (∀ i : CauchyPhysicalNativeCells.Index RR,
        ∀ᵐ s ∂volume.restrict (A i).support,
        (A i).point s ∈ carrier \ CauchyPhysicalNativeCells.contactNodes RR N ∧
        ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
          (A i).point s+((((ε i.1*τ)*h:ℝ):ℂ)*I)*(A i).tangent s ∉ carrier) ∧
      (∃ Np : Set ℂ, Np.Finite ∧
        ∀ i j, i ≠ j → (d8StoppedContourSource E M i).closedSource ∩
          (d8StoppedContourSource E M j).closedSource ⊆ Np) ∧
      (∀ i j : CauchyPhysicalNativeCells.Index RR, i ≠ j →
        ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∉ (A j).closedSource) ∧
      (Fintype.card (CauchyPhysicalNativeCells.Index RR) : ℝ) ≤ C₀/ρ ∧
      (∀ bank par : Bool,
        (R bank (.inl (false,par))).StoppedRadialLiteral L (jL bank) par ρ q.c₁ q.C₁ (stopL bank) ∧
        (R bank (.inl (true,par))).StoppedRadialLiteral U (jU bank) par ρ q.c₁ q.C₁ (stopU bank)) ∧
      (∀ bank (k : Option Bool), 0 ≤ (R bank (.inr k)).length ∧ (R bank (.inr k)).length ≤ ρ) ∧
      (∀ bank, 2*(q.C₁*ρ) ≤ stopL bank ∧ 2*(q.C₁*ρ) ≤ stopU bank) ∧
      (∀ bank (k : Option Bool), CauchyPhysicalGraphHeightBudget (R bank (.inr k)).parentPoint
        (d8MiddleGraphFn (gL bank) (c bank) (gU bank) k)
        (R bank (.inr k)).parentLength (d8MiddleLower lL rL (-rU) k)
        (d8MiddleUpper rL (-rU) (-lU) k) (Vm k)) ∧
      ∃ T, D8StoppedArcMatrixCertificate E M R circle (fun _ => d8StoppedLipParent_direction)
        (C₀^2*B₀*(ρ^2)⁻¹) T := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c G hBand
    jL jU sL sU lower upper β Bvel BP KP BV TB PB SB Vm C₀ B₀
  obtain ⟨stopL,stopU,M,R,N,hLip,hStops,hLabels,hSeams,hN,hNormal,hCount,hRad,hLengths,hStopLo,hHeights,hMatrix⟩ :=
    d8ActualStoppedContour_nativeGeometryAndMatrixWithSeamsAndBudgets hE₀ hX hR₀ UC hp E U L DU DL
      hA hB hoU hoL hLinU hLinL hCU hCL hZU hZL hρU hρL hCollarU hCollarL hDepth
      hLower hUpper hρ hR hdlo hdhi hSmall hCbig circle hCircle hχL hχU hBand
  have hAt : (E true).chart.tip.im = p 1 := by
    rw [hA]; simp [d8CircleCenter,cauchyD8CircleCenter,Complex.mul_im]
  have hBt : (E false).chart.tip.im = -(p 1) := by
    rw [hB]; simp [d8CircleCenter,cauchyD8CircleCenter,Complex.mul_im]
  obtain ⟨hρ',_,_,hρδ,hClear,_,_,_⟩ := d8OperatorRhoMax_allClearances q hρ
  have hStrictL (right : Bool) : 2*(q.C₁*ρ) < stopL right :=
    (q.transition_radius hρ').trans_lt (hStops right).1.1
  have hStrictU (right : Bool) : 2*(q.C₁*ρ) < stopU right :=
    (q.transition_radius hρ').trans_lt (hStops right).2.1
  obtain ⟨Np,hNp,hParent,hAnch⟩ :=
    d8ActualStoppedContour_parentContacts_and_nativeAnchors E U L DU DL
      hAt hBt hoU hoL hLinU hLinL hZU hZL hρU hρL hCollarU hCollarL hDepth hρ'
      hdlo hdhi hSmall hCbig hρδ hClear hχL hχU M _ hLip stopL stopU R hBand hLabels
      (fun right => ⟨(hStops right).1,hStrictL right,(hSeams right).1⟩)
      (fun right => ⟨(hStops right).2,hStrictU right,(hSeams right).2⟩)
  exact ⟨stopL,stopU,M,R,N,hLip,hStops,hLabels,hSeams,hN,hNormal,
    ⟨Np,hNp,hParent⟩,hAnch,hCount,hRad,hLengths,hStopLo,hHeights,hMatrix⟩


set_option maxHeartbeats 3000000 in
/-- The pre-existing public projection, without the additional retained receipts. -/
theorem d8ActualStoppedContour_nativeGeometryAndMatrixWithAnchors
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    (UC : D8CentralNativeUniformData C E₀ X R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ} {ρ dhi dlo : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip = d8CircleCenter (p 0) (p 1) true)
    (hB : (E false).chart.tip = d8CircleCenter (p 0) (p 1) false)
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hCU : (E true).C = max 1 ((9/8 : ℝ)*‖U.Z₁ 0‖*q.C₁))
    (hCL : (E false).C = max 1 ((9/8 : ℝ)*‖L.Z₁ 0‖*q.C₁))
    (hZU : (E true).chart.Z = U.Z) (hZL : (E false).chart.Z = L.Z)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hCollarU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hCollarL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀:ℂ))).im)
    (hUpper : (U.Z (-(q.t₀:ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 (d8OperatorRhoMax q)) (hR : ρ ≤ R₀)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hCbig : 2*dhi ≤ q.C₁)
    (circle : Bool → ℝ) (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1) :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (L.Z (-(t:ℂ))).im = L.Z (-(t:ℂ))) →
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (U.Z (-(t:ℂ))).im = U.Z (-(t:ℂ))) →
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
    let G := fun right => d8LipMiddleAbscissa rL (-rU) (gL right) (c right) (gU right)
    (Icc lL (-lU) ⊆ Icc (-(p 1)+q.my*q.t₀) (p 1-q.my*q.t₀)) →
    let jL := endpointLensUpper false
    let jU := endpointLensUpper true
    let sL := fun right => ((E false).collar (jL right)).start
    let sU := fun right => ((E true).collar (jU right)).start
    let lower := fun right => L.Z ∘ lensTransition ρ q.c₁ q.C₁ (jL right)
    let upper := fun right => U.Z ∘ lensTransition ρ q.c₁ q.C₁ (jU right)
    let β := max (q.c₁/q.m) 1
    let Bvel := q.U/q.m
    let BP := Bvel+(2/w)*((1+β)*R₀)
    let KP := q.K*(1+Bvel^2)/q.m+(4/w)*(2*Bvel)+(15/w^2)*((1+β)*R₀)
    let BV := BP+1
    let TB := d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S+1
    let PB := q.S/2+(d8LensTurnSpeedCap dlo*q.S)*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S
    let SB := R₀+((BP+1)*(3*w))*max ((2*KP/(1:ℝ)^2)*R₀) 1
    let Vm : Option Bool → ℝ := fun k => if k = none then UC.speedCap else BV
    let C₀ := (54+4*TB)*R₀+4*(PB/q.C₁)+4*SB+2*UC.countCap
    let B₀ := d8ActualEntryCap q dlo dhi Vm
    ∃ (stopL stopU : Bool → ℝ) (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
      (R : ∀ right j, CauchyPhysicalNativeArcRefinement (M right j)) (N : Set ℂ),
      let Lip := fun right =>
        openedLipWalk (lower right) (graphPoint (G right)) (upper right)
          (sL right) (stopL right) lL (-lU) (sU right) (stopU right) ''
            Icc 0 ((stopL right-sL right)+((-lU)-lL)+(stopU right-sU right))
      let RR := d8StoppedArcParents E M R
      let A := CauchyPhysicalNativeCells.physicalSource RR
      let ε := d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction)
      let carrier := (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ right, Lip right)
      (∀ right, Lip right =
        ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
          ⋃ j, (M right j).closedSource)) ∧
      (∀ right, stopL right ∈ Ioo q.lower q.upper ∧ stopU right ∈ Ioo q.lower q.upper) ∧
      (∀ right, D8StoppedLipLabelCarriers (M right) L.Z U.Z ρ q.c₁ q.C₁ (stopL right) (stopU right)
        (jL right) (jU right) (gL right) (c right) (gU right) lL rL (-rU) (-lU)) ∧
      (∀ right,
        L.Z (lensHorizontal (q.c₁*ρ) (jL right) (stopL right)) = graphPoint (gL right) lL ∧
        U.Z (lensHorizontal (q.c₁*ρ) (jU right) (stopU right)) = graphPoint (gU right) (-lU)) ∧
      (CauchyPhysicalNativeCells.contactNodes RR N).Finite ∧
      (∀ i : CauchyPhysicalNativeCells.Index RR,
        ∀ᵐ s ∂volume.restrict (A i).support,
        (A i).point s ∈ carrier \ CauchyPhysicalNativeCells.contactNodes RR N ∧
        ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
          (A i).point s+((((ε i.1*τ)*h:ℝ):ℂ)*I)*(A i).tangent s ∉ carrier) ∧
      (∃ Np : Set ℂ, Np.Finite ∧
        ∀ i j, i ≠ j → (d8StoppedContourSource E M i).closedSource ∩
          (d8StoppedContourSource E M j).closedSource ⊆ Np) ∧
      (∀ i j : CauchyPhysicalNativeCells.Index RR, i ≠ j →
        ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∉ (A j).closedSource) ∧
      (Fintype.card (CauchyPhysicalNativeCells.Index RR) : ℝ) ≤ C₀/ρ ∧
      ∃ T, D8StoppedArcMatrixCertificate E M R circle (fun _ => d8StoppedLipParent_direction)
        (C₀^2*B₀*(ρ^2)⁻¹) T := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c G hBand
    jL jU sL sU lower upper β Bvel BP KP BV TB PB SB Vm C₀ B₀
  obtain ⟨stopL,stopU,M,R,N,hLip,hStops,hLabels,hSeams,hN,hNormal,hParent,hAnch,hCount,_,_,_,_,hMatrix⟩ :=
    d8ActualStoppedContour_nativeGeometryAndMatrixWithAnchorsAndBudgets hE₀ hX hR₀ UC hp E U L DU DL
      hA hB hoU hoL hLinU hLinL hCU hCL hZU hZL hρU hρL hCollarU hCollarL hDepth
      hLower hUpper hρ hR hdlo hdhi hSmall hCbig circle hCircle hχL hχU hBand
  exact ⟨stopL,stopU,M,R,N,hLip,hStops,hLabels,hSeams,hN,hNormal,hParent,hAnch,hCount,hMatrix⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedContour_nativeGeometryAndMatrixWithAnchors

#print axioms Nuttall.DeficitI.d8ActualStoppedContour_nativeGeometryAndMatrixWithAnchorsAndBudgets
