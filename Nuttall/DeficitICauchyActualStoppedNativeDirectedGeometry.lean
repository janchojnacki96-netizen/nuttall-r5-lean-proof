import Nuttall.DeficitICauchyActualNativeCellCount
import Nuttall.DeficitICauchyActualCommonParentContacts
import Nuttall.DeficitICauchyActualStoppedLipRefinements
import Nuttall.DeficitICauchyActualNativeDirectedRefinement

/-! The actual clipped opened contour has directed, genuine native
arclength cells and almost-everywhere off-contour normal approaches.
All chart witnesses, native collars, clipped stops, middle graph and
circle orientation are kept in the same package. No analytic boundary
limit or global operator estimate is asserted here. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend Nuttall.DeficitI.LensActualEndpointSupport
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds

namespace Nuttall.DeficitI

set_option maxHeartbeats 1500000 in
theorem d8ActualStoppedContour_nativeDirectedGeometryWithUniformNativeBudgets
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    (UC : D8CentralNativeUniformData C E₀ X R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ} {ρ dhi dlo : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip.im = p 1) (hB : (E false).chart.tip.im = -(p 1))
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hZU : (E true).chart.Z = U.Z) (hZL : (E false).chart.Z = L.Z)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hCollarU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hCollarL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀:ℂ))).im)
    (hUpper : (U.Z (-(q.t₀:ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R₀)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hCbig : 2*dhi ≤ q.C₁)
    (hρδ : ρ < q.my*q.t₀) (hClear : q.V*(2*(q.C₁*ρ)) < q.my*q.t₀)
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
    ∃ (stopL stopU : Bool → ℝ) (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
      (R : ∀ right j, CauchyPhysicalNativeArcRefinement (M right j)) (N : Set ℂ),
      let Lip := fun right =>
        openedLipWalk (lower right) (graphPoint (G right)) (upper right)
          (sL right) (stopL right) lL (-lU) (sU right) (stopU right) ''
            Icc 0 ((stopL right-sL right)+((-lU)-lL)+(stopU right-sU right))
      let RR := CauchyPhysicalNativeCells.stoppedContourParents E M (fun right j => (R right j).cells)
      let A := CauchyPhysicalNativeCells.physicalSource RR
      let ε := d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction)
      let carrier := (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ right, Lip right)
      (∀ right, Lip right =
        ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
          ⋃ j, (M right j).closedSource)) ∧
      (∀ right, stopL right ∈ Ioo q.lower q.upper ∧ stopU right ∈ Ioo q.lower q.upper) ∧
      (CauchyPhysicalNativeCells.contactNodes RR N).Finite ∧
      (∀ i : CauchyPhysicalNativeCells.Index RR,
        ∀ᵐ s ∂volume.restrict (A i).support,
        (A i).point s ∈ carrier \ CauchyPhysicalNativeCells.contactNodes RR N ∧
        ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
          (A i).point s+((((ε i.1*τ)*h:ℝ):ℂ)*I)*(A i).tangent s ∉ carrier) ∧
      (∀ right, D8StoppedLipLabelCarriers (M right) L.Z U.Z ρ q.c₁ q.C₁ (stopL right) (stopU right)
        (jL right) (jU right) (gL right) (c right) (gU right) lL rL (-rU) (-lU)) ∧
      (∀ right par : Bool,
        (R right (.inl (false,par))).StoppedRadialLiteral L (jL right) par ρ q.c₁ q.C₁ (stopL right) ∧
        (R right (.inl (true,par))).StoppedRadialLiteral U (jU right) par ρ q.c₁ q.C₁ (stopU right)) ∧
      (∀ right (j : Option Bool), 0 ≤ (R right (.inr j)).length ∧ (R right (.inr j)).length ≤ ρ) ∧
      (∀ right, 2*(q.C₁*ρ) ≤ stopL right ∧ 2*(q.C₁*ρ) ≤ stopU right) ∧
      (∀ right,
        L.Z (lensHorizontal (q.c₁*ρ) (jL right) (stopL right)) = graphPoint (gL right) lL ∧
        U.Z (lensHorizontal (q.c₁*ρ) (jU right) (stopU right)) = graphPoint (gU right) (-lU)) ∧
      (∀ right, CauchyPhysicalGraphHeightBudget (R right (.inr (some false))).parentPoint (gL right)
          (R right (.inr (some false))).parentLength lL rL BV ∧
        CauchyPhysicalGraphHeightBudget (R right (.inr (some true))).parentPoint (gU right)
          (R right (.inr (some true))).parentLength (-rU) (-lU) BV ∧
        CauchyPhysicalGraphHeightBudget (R right (.inr none)).parentPoint (c right)
          (R right (.inr none)).parentLength rL (-rU) UC.speedCap) ∧
      (Fintype.card (CauchyPhysicalNativeCells.Index RR) : ℝ) ≤
        ((54+4*TB)*R₀+4*(PB/q.C₁)+4*SB+2*UC.countCap)/ρ := by
  classical
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c G hBand jL jU sL sU lower upper β Bvel BP KP BV TB PB SB
  have hBank (right : Bool) := d8ActualStoppedLip_nativeSourceCoverWithLabels hE₀ hX hp
    U L DU DL hA hB hDepth hLower hUpper hρ hdlo hdhi hSmall E right hZL hZU hρL hρU
    (hCollarL (jL right)) (hCollarU (jU right)) hχL hχU
  choose stopL stopU M hSL hSU hInj hLabels hG hLip using hBank
  let Lip := fun right =>
    openedLipWalk (lower right) (graphPoint (G right)) (upper right)
      (sL right) (stopL right) lL (-lU) (sU right) (stopU right) ''
        Icc 0 ((stopL right-sL right)+((-lU)-lL)+(stopU right-sU right))
  have hRByBank (right : Bool) :
      ∃ W : ∀ j, CauchyPhysicalNativeArcRefinement (M right j),
        (∀ tip : Bool, ((W (.inl (tip,false))).cells.count : ℝ) ≤ TB ∧
          ((W (.inl (tip,true))).cells.count : ℝ) ≤ PB/(q.C₁*ρ)) ∧
        (∀ tip : Bool, ((W (.inr (some tip))).cells.count : ℝ) ≤ SB/ρ) ∧
        ((W (.inr none)).cells.count : ℝ) ≤ UC.countCap/ρ ∧
        (∀ par : Bool,
          (W (.inl (false,par))).StoppedRadialLiteral L (jL right) par ρ q.c₁ q.C₁ (stopL right) ∧
          (W (.inl (true,par))).StoppedRadialLiteral U (jU right) par ρ q.c₁ q.C₁ (stopU right)) ∧
        (∀ j : Option Bool, 0 ≤ (W (.inr j)).length ∧ (W (.inr j)).length ≤ ρ) ∧
        CauchyPhysicalGraphHeightBudget (W (.inr (some false))).parentPoint (gL right)
          (W (.inr (some false))).parentLength lL rL BV ∧
        CauchyPhysicalGraphHeightBudget (W (.inr (some true))).parentPoint (gU right)
          (W (.inr (some true))).parentLength (-rU) (-lU) BV ∧
        CauchyPhysicalGraphHeightBudget (W (.inr none)).parentPoint (c right)
          (W (.inr none)).parentLength rL (-rU) UC.speedCap := by
    obtain ⟨RC,hCntRad,hCntSplice,hCntCenter,hRC,hRM,hRL,hRU,hCC⟩ :=
      d8ActualStoppedLip_nativeRefinementsWithUniformQuantitativeBudget hE₀ hX hR₀ UC hp U L DU DL
        hA hB hDepth hLower hUpper hρ hR hdlo hdhi hSmall
        ⟨(hSL right).2.1.le,(hSL right).1.2.le⟩ ⟨(hSU right).2.1.le,(hSU right).1.2.le⟩
        right (M right) hχL hχU (hLabels right)
    exact ⟨RC,hCntRad,hCntSplice,hCntCenter,hRC,hRM,hRL,hRU,hCC⟩
  choose R hRall using hRByBank
  obtain ⟨N,hN,hParent⟩ := d8ActualStoppedContour_has_finiteParentContacts E U L DU DL
    hA hB hoU hoL hLinU hLinL hZU hZL hρU hρL hCollarU hCollarL hDepth hρ
      hdlo hdhi hSmall hCbig hρδ hClear hχL hχU M Lip hLip stopL stopU hBand hLabels hSL hSU
  refine ⟨stopL,stopU,M,R,N,hLip,(fun right => ⟨(hSL right).1,(hSU right).1⟩),?_,?_,hLabels,(fun right => (hRall right).2.2.2.1),(fun right => (hRall right).2.2.2.2.1),?_,?_,?_,?_⟩
  · exact CauchyPhysicalNativeCells.contactNodes_finite _ hN
  · exact d8StoppedContour_nativeRefined_directed_traceSchedule E M Lip circle
      (fun _ => d8StoppedLipParent_direction) hCircle hLip (fun right j => (R right j).cells) N hN hParent
  · intro right
    exact ⟨(hSL right).2.1.le,(hSU right).2.1.le⟩
  · intro right
    exact ⟨(hSL right).2.2,(hSU right).2.2⟩
  · intro right
    exact (hRall right).2.2.2.2.2
  · let RR := CauchyPhysicalNativeCells.stoppedContourParents E M (fun right j => (R right j).cells)
    have hT : 0 ≤ TB := (Nat.cast_nonneg ((R false (.inl (false,false))).cells.count)).trans
      ((hRall false).1 false).1
    have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
    have hPB : PB/(q.C₁*ρ) = (PB/q.C₁)/ρ := by
      field_simp [hC.ne',hρ.1.ne'] <;> ring
    have hRad (right tip : Bool) :
        ((RR (.inr (right,.inl (tip,false)))).count : ℝ) ≤ TB ∧
        ((RR (.inr (right,.inl (tip,true)))).count : ℝ) ≤ (PB/q.C₁)/ρ := by
      exact ⟨((hRall right).1 tip).1,((hRall right).1 tip).2.trans_eq hPB⟩
    exact d8StoppedContour_nativeCellCount_scaled RR (fun _ _ => rfl) hρ.1 hR hT hRad
      (fun right tip => (hRall right).2.1 tip) (fun right => (hRall right).2.2.1)

set_option maxHeartbeats 1500000 in
theorem d8ActualStoppedContour_nativeDirectedGeometryWithArcChartsAndOperatorReceiptsAndHeightBudgets
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ} {ρ dhi dlo : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip.im = p 1) (hB : (E false).chart.tip.im = -(p 1))
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hZU : (E true).chart.Z = U.Z) (hZL : (E false).chart.Z = L.Z)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hCollarU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hCollarL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀:ℂ))).im)
    (hUpper : (U.Z (-(q.t₀:ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R₀)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hCbig : 2*dhi ≤ q.C₁)
    (hρδ : ρ < q.my*q.t₀) (hClear : q.V*(2*(q.C₁*ρ)) < q.my*q.t₀)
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
    let BV := (q.U/q.m+(2/w)*((1+max (q.c₁/q.m) 1)*R₀))+1
    ∃ (stopL stopU : Bool → ℝ) (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
      (R : ∀ right j, CauchyPhysicalNativeArcRefinement (M right j)) (N : Set ℂ),
      let Lip := fun right =>
        openedLipWalk (lower right) (graphPoint (G right)) (upper right)
          (sL right) (stopL right) lL (-lU) (sU right) (stopU right) ''
            Icc 0 ((stopL right-sL right)+((-lU)-lL)+(stopU right-sU right))
      let RR := CauchyPhysicalNativeCells.stoppedContourParents E M (fun right j => (R right j).cells)
      let A := CauchyPhysicalNativeCells.physicalSource RR
      let ε := d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction)
      let carrier := (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ right, Lip right)
      (∀ right, Lip right =
        ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
          ⋃ j, (M right j).closedSource)) ∧
      (∀ right, stopL right ∈ Ioo q.lower q.upper ∧ stopU right ∈ Ioo q.lower q.upper) ∧
      (CauchyPhysicalNativeCells.contactNodes RR N).Finite ∧
      (∀ i : CauchyPhysicalNativeCells.Index RR,
        ∀ᵐ s ∂volume.restrict (A i).support,
        (A i).point s ∈ carrier \ CauchyPhysicalNativeCells.contactNodes RR N ∧
        ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
          (A i).point s+((((ε i.1*τ)*h:ℝ):ℂ)*I)*(A i).tangent s ∉ carrier) ∧
      (∀ right, D8StoppedLipLabelCarriers (M right) L.Z U.Z ρ q.c₁ q.C₁ (stopL right) (stopU right)
        (jL right) (jU right) (gL right) (c right) (gU right) lL rL (-rU) (-lU)) ∧
      (∀ right par : Bool,
        (R right (.inl (false,par))).StoppedRadialLiteral L (jL right) par ρ q.c₁ q.C₁ (stopL right) ∧
        (R right (.inl (true,par))).StoppedRadialLiteral U (jU right) par ρ q.c₁ q.C₁ (stopU right)) ∧
      (∀ right (j : Option Bool), 0 ≤ (R right (.inr j)).length ∧ (R right (.inr j)).length ≤ ρ) ∧
      (∀ right, 2*(q.C₁*ρ) ≤ stopL right ∧ 2*(q.C₁*ρ) ≤ stopU right) ∧
      (∀ right,
        L.Z (lensHorizontal (q.c₁*ρ) (jL right) (stopL right)) = graphPoint (gL right) lL ∧
        U.Z (lensHorizontal (q.c₁*ρ) (jU right) (stopU right)) = graphPoint (gU right) (-lU)) ∧
      (∀ right, CauchyPhysicalGraphHeightBudget (R right (.inr (some false))).parentPoint (gL right)
          (R right (.inr (some false))).parentLength lL rL BV ∧
        CauchyPhysicalGraphHeightBudget (R right (.inr (some true))).parentPoint (gU right)
          (R right (.inr (some true))).parentLength (-rU) (-lU) BV ∧
        (∃ VC > 0, CauchyPhysicalGraphHeightBudget (R right (.inr none)).parentPoint (c right)
          (R right (.inr none)).parentLength rL (-rU) VC)) := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c G hBand jL jU sL sU lower upper BV
  let UC := d8ActualCentralNativeUniform hE₀ hX hR₀
  obtain ⟨stopL,stopU,M,R,N,hLip,hEnds,hN,hNorm,hLabels,hRad,hLen,hRStop,hSeams,hHeight,_⟩ :=
    d8ActualStoppedContour_nativeDirectedGeometryWithUniformNativeBudgets hE₀ hX hR₀ UC hp E U L DU DL hA hB hoU hoL hLinU hLinL hZU hZL hρU hρL
      hCollarU hCollarL hDepth hLower hUpper hρ hR hdlo hdhi hSmall hCbig hρδ hClear
      circle hCircle hχL hχU hBand
  refine ⟨stopL,stopU,M,R,N,hLip,hEnds,hN,hNorm,hLabels,hRad,hLen,hRStop,hSeams,?_⟩
  intro right
  exact ⟨(hHeight right).1,(hHeight right).2.1,UC.speedCap,UC.speedCap_pos,(hHeight right).2.2⟩

set_option maxHeartbeats 1500000 in
theorem d8ActualStoppedContour_nativeDirectedGeometryWithArcChartsAndOperatorReceipts
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ} {ρ dhi dlo : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip.im = p 1) (hB : (E false).chart.tip.im = -(p 1))
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hZU : (E true).chart.Z = U.Z) (hZL : (E false).chart.Z = L.Z)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hCollarU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hCollarL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀:ℂ))).im)
    (hUpper : (U.Z (-(q.t₀:ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R₀)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hCbig : 2*dhi ≤ q.C₁)
    (hρδ : ρ < q.my*q.t₀) (hClear : q.V*(2*(q.C₁*ρ)) < q.my*q.t₀)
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
    ∃ (stopL stopU : Bool → ℝ) (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
      (R : ∀ right j, CauchyPhysicalNativeArcRefinement (M right j)) (N : Set ℂ),
      let Lip := fun right =>
        openedLipWalk (lower right) (graphPoint (G right)) (upper right)
          (sL right) (stopL right) lL (-lU) (sU right) (stopU right) ''
            Icc 0 ((stopL right-sL right)+((-lU)-lL)+(stopU right-sU right))
      let RR := CauchyPhysicalNativeCells.stoppedContourParents E M (fun right j => (R right j).cells)
      let A := CauchyPhysicalNativeCells.physicalSource RR
      let ε := d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction)
      let carrier := (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ right, Lip right)
      (∀ right, Lip right =
        ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
          ⋃ j, (M right j).closedSource)) ∧
      (∀ right, stopL right ∈ Ioo q.lower q.upper ∧ stopU right ∈ Ioo q.lower q.upper) ∧
      (CauchyPhysicalNativeCells.contactNodes RR N).Finite ∧
      (∀ i : CauchyPhysicalNativeCells.Index RR,
        ∀ᵐ s ∂volume.restrict (A i).support,
        (A i).point s ∈ carrier \ CauchyPhysicalNativeCells.contactNodes RR N ∧
        ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
          (A i).point s+((((ε i.1*τ)*h:ℝ):ℂ)*I)*(A i).tangent s ∉ carrier) ∧
      (∀ right, D8StoppedLipLabelCarriers (M right) L.Z U.Z ρ q.c₁ q.C₁ (stopL right) (stopU right)
        (jL right) (jU right) (gL right) (c right) (gU right) lL rL (-rU) (-lU)) ∧
      (∀ right par : Bool,
        (R right (.inl (false,par))).StoppedRadialLiteral L (jL right) par ρ q.c₁ q.C₁ (stopL right) ∧
        (R right (.inl (true,par))).StoppedRadialLiteral U (jU right) par ρ q.c₁ q.C₁ (stopU right)) ∧
      (∀ right (j : Option Bool), 0 ≤ (R right (.inr j)).length ∧ (R right (.inr j)).length ≤ ρ) ∧
      (∀ right, 2*(q.C₁*ρ) ≤ stopL right ∧ 2*(q.C₁*ρ) ≤ stopU right) := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c G hBand jL jU sL sU lower upper
  obtain ⟨stopL,stopU,M,R,N,hLip,hEnds,hN,hNorm,hLabels,hRad,hLen,hRStop,_,_⟩ :=
    d8ActualStoppedContour_nativeDirectedGeometryWithArcChartsAndOperatorReceiptsAndHeightBudgets
      hE₀ hX hR₀ hp E U L DU DL hA hB hoU hoL hLinU hLinL hZU hZL hρU hρL
      hCollarU hCollarL hDepth hLower hUpper hρ hR hdlo hdhi hSmall hCbig hρδ hClear
      circle hCircle hχL hχU hBand
  exact ⟨stopL,stopU,M,R,N,hLip,hEnds,hN,hNorm,hLabels,hRad,hLen,hRStop⟩

set_option maxHeartbeats 1500000 in
theorem d8ActualStoppedContour_nativeDirectedGeometryWithArcCharts
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ} {ρ dhi dlo : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip.im = p 1) (hB : (E false).chart.tip.im = -(p 1))
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hZU : (E true).chart.Z = U.Z) (hZL : (E false).chart.Z = L.Z)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hCollarU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hCollarL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀:ℂ))).im)
    (hUpper : (U.Z (-(q.t₀:ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R₀)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hCbig : 2*dhi ≤ q.C₁)
    (hρδ : ρ < q.my*q.t₀) (hClear : q.V*(2*(q.C₁*ρ)) < q.my*q.t₀)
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
    ∃ (stopL stopU : Bool → ℝ) (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
      (R : ∀ right j, CauchyPhysicalNativeArcRefinement (M right j)) (N : Set ℂ),
      let Lip := fun right =>
        openedLipWalk (lower right) (graphPoint (G right)) (upper right)
          (sL right) (stopL right) lL (-lU) (sU right) (stopU right) ''
            Icc 0 ((stopL right-sL right)+((-lU)-lL)+(stopU right-sU right))
      let RR := CauchyPhysicalNativeCells.stoppedContourParents E M (fun right j => (R right j).cells)
      let A := CauchyPhysicalNativeCells.physicalSource RR
      let ε := d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction)
      let carrier := (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ right, Lip right)
      (∀ right, Lip right =
        ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
          ⋃ j, (M right j).closedSource)) ∧
      (∀ right, stopL right ∈ Ioo q.lower q.upper ∧ stopU right ∈ Ioo q.lower q.upper) ∧
      (CauchyPhysicalNativeCells.contactNodes RR N).Finite ∧
      (∀ i : CauchyPhysicalNativeCells.Index RR,
        ∀ᵐ s ∂volume.restrict (A i).support,
        (A i).point s ∈ carrier \ CauchyPhysicalNativeCells.contactNodes RR N ∧
        ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
          (A i).point s+((((ε i.1*τ)*h:ℝ):ℂ)*I)*(A i).tangent s ∉ carrier) := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c G hBand jL jU sL sU lower upper
  obtain ⟨stopL,stopU,M,R,N,hLip,hEnds,hN,hNorm,_,_,_,_⟩ :=
    d8ActualStoppedContour_nativeDirectedGeometryWithArcChartsAndOperatorReceipts
      hE₀ hX hR₀ hp E U L DU DL hA hB hoU hoL hLinU hLinL hZU hZL hρU hρL
      hCollarU hCollarL hDepth hLower hUpper hρ hR hdlo hdhi hSmall hCbig hρδ hClear
      circle hCircle hχL hχU hBand
  exact ⟨stopL,stopU,M,R,N,hLip,hEnds,hN,hNorm⟩

/- Geometric projection retaining the existing public signature. -/
set_option maxHeartbeats 1500000 in
theorem d8ActualStoppedContour_nativeDirectedGeometry
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ} {ρ dhi dlo : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip.im = p 1) (hB : (E false).chart.tip.im = -(p 1))
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hZU : (E true).chart.Z = U.Z) (hZL : (E false).chart.Z = L.Z)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hCollarU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hCollarL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀:ℂ))).im)
    (hUpper : (U.Z (-(q.t₀:ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R₀)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hCbig : 2*dhi ≤ q.C₁)
    (hρδ : ρ < q.my*q.t₀) (hClear : q.V*(2*(q.C₁*ρ)) < q.my*q.t₀)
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
    ∃ (stopL stopU : Bool → ℝ) (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
      (R : ∀ right j, CauchyPhysicalNativeCells (M right j)) (N : Set ℂ),
      let Lip := fun right =>
        openedLipWalk (lower right) (graphPoint (G right)) (upper right)
          (sL right) (stopL right) lL (-lU) (sU right) (stopU right) ''
            Icc 0 ((stopL right-sL right)+((-lU)-lL)+(stopU right-sU right))
      let RR := CauchyPhysicalNativeCells.stoppedContourParents E M R
      let A := CauchyPhysicalNativeCells.physicalSource RR
      let ε := d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction)
      let carrier := (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ right, Lip right)
      (∀ right, Lip right =
        ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
          ⋃ j, (M right j).closedSource)) ∧
      (∀ right, stopL right ∈ Ioo q.lower q.upper ∧ stopU right ∈ Ioo q.lower q.upper) ∧
      (CauchyPhysicalNativeCells.contactNodes RR N).Finite ∧
      (∀ i : CauchyPhysicalNativeCells.Index RR,
        ∀ᵐ s ∂volume.restrict (A i).support,
        (A i).point s ∈ carrier \ CauchyPhysicalNativeCells.contactNodes RR N ∧
        ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
          (A i).point s+((((ε i.1*τ)*h:ℝ):ℂ)*I)*(A i).tangent s ∉ carrier) := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c G hBand jL jU sL sU lower upper
  obtain ⟨stopL,stopU,M,R,N,hLip,hEnds,hN,hNorm⟩ :=
    d8ActualStoppedContour_nativeDirectedGeometryWithArcCharts hE₀ hX hR₀ hp E U L DU DL hA hB hoU hoL hLinU hLinL hZU hZL hρU hρL
      hCollarU hCollarL hDepth hLower hUpper hρ hR hdlo hdhi hSmall hCbig hρδ hClear
      circle hCircle hχL hχU hBand
  exact ⟨stopL,stopU,M,(fun right j => (R right j).cells),N,hLip,hEnds,hN,hNorm⟩

end Nuttall.DeficitI
