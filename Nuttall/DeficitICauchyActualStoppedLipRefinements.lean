import Nuttall.DeficitICauchyActualCentralNativeUniformData
import Nuttall.DeficitICauchyActualNativeRefinementConstructors
import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitICauchyActualNativeSpliceShortSources
import Nuttall.DeficitICauchyActualFixedWindowCentralHeights

/-! On one exact labeled bank, construct all seven genuine native
cell families at the same stopped positions. The fixed-turn and
scaled parallel/splice/central count bounds are retained. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds

namespace Nuttall.DeficitI

set_option maxHeartbeats 800000 in
theorem d8ActualStoppedLip_nativeRefinementsWithUniformQuantitativeBudget
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    (UC : D8CentralNativeUniformData C E₀ X R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ}
    {ρ dlo dhi stopL stopU : ℝ}
    (U : PhysicalEndpointInverseCertificate A FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate B FL q.R q.S dlo dhi q.K)
    (DU : Chart q A (fun z => FU (z-A)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q B (fun z => FL (z-B)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : A.im = p 1) (hB : B.im = -(p 1)) (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀ : ℂ))).im) (hUpper : (U.Z (-(q.t₀ : ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R₀) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁)
    (hSL : stopL ∈ Icc (2*(q.C₁*ρ)) q.upper) (hSU : stopU ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (right : Bool) (M : D8StoppedLipParent → CauchyAnalyticSource) :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (L.Z (-(t : ℂ))).im = L.Z (-(t : ℂ))) →
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (U.Z (-(t : ℂ))).im = U.Z (-(t : ℂ))) →
    let w := d8AxisFixedWidth q
    let yL := (L.Z (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn U.Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := d8ActualOldHorizontalBank q L.Z false right ρ
    let xU := fun u => d8ActualOldHorizontalBank q U.Z true right ρ (-u)
    let gL := joinedPhysical lL rL aL w ρ right χ xL
    let gU := fun y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) xU (-y)
    let c := fun y => χ y+sideSign right*ρ
    D8StoppedLipLabelCarriers M L.Z U.Z ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL (-rU) (-lU) →
    let β := max (q.c₁/q.m) 1
    let Bvel := q.U/q.m
    let K := q.K*(1+Bvel^2)/q.m
    let BP := Bvel+(2/w)*((1+β)*R₀)
    let KP := K+(4/w)*(2*Bvel)+(15/w^2)*((1+β)*R₀)
    let spliceCap := R₀+((BP+1)*(3*w))*max ((2*KP/(1:ℝ)^2)*R₀) 1
    let turnCap := d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S+1
    let parNum := q.S/2+(d8LensTurnSpeedCap dlo*q.S)*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S
    ∃ T : ∀ i, CauchyPhysicalNativeArcRefinement (M i),
      (∀ tip : Bool, ((T (.inl (tip,false))).cells.count : ℝ) ≤ turnCap ∧
        ((T (.inl (tip,true))).cells.count : ℝ) ≤ parNum/(q.C₁*ρ)) ∧
      (∀ tip : Bool, ((T (.inr (some tip))).cells.count : ℝ) ≤ spliceCap/ρ) ∧
      ((T (.inr none)).cells.count : ℝ) ≤ UC.countCap/ρ ∧
      (∀ par : Bool,
        (T (.inl (false,par))).StoppedRadialLiteral L (endpointLensUpper false right) par ρ q.c₁ q.C₁ stopL ∧
        (T (.inl (true,par))).StoppedRadialLiteral U (endpointLensUpper true right) par ρ q.c₁ q.C₁ stopU) ∧
      (∀ j : Option Bool, 0 ≤ (T (.inr j)).length ∧ (T (.inr j)).length ≤ ρ) ∧
      CauchyPhysicalGraphHeightBudget (T (.inr (some false))).parentPoint gL
        (T (.inr (some false))).parentLength lL rL (BP+1) ∧
      CauchyPhysicalGraphHeightBudget (T (.inr (some true))).parentPoint gU
        (T (.inr (some true))).parentLength (-rU) (-lU) (BP+1) ∧
      CauchyPhysicalGraphHeightBudget (T (.inr none)).parentPoint c
        (T (.inr none)).parentLength rL (-rU) UC.speedCap := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c H
    β Bvel K BP KP spliceCap turnCap parNum
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hSup : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hLS : stopL < q.S := hSL.2.trans_lt hSup
  have hUS : stopU < q.S := hSU.2.trans_lt hSup
  have h2 : 2*(q.C₁*ρ) < q.S := hSL.1.trans_lt hLS
  let jL := endpointLensUpper false right
  let jU := endpointLensUpper true right
  obtain ⟨TL,hTLlit,hTL⟩ := CauchyPhysicalNativeCells.exists_nativeTurn_refinementWithArcChartsAndLiteralParent L jL
    hρ.1 q.c₁_pos hC hSmall hdlo hdhi h2 H.lowerTurn
  obtain ⟨TU,hTUlit,hTU⟩ := CauchyPhysicalNativeCells.exists_nativeTurn_refinementWithArcChartsAndLiteralParent U jU
    hρ.1 q.c₁_pos hC hSmall hdlo hdhi h2 H.upperTurn
  obtain ⟨PL,hPLlit,hPL⟩ := CauchyPhysicalNativeCells.exists_nativeParallel_refinementWithArcChartsAndLiteralParent L jL
    hρ.1 q.c₁_pos hC hSmall hdlo hdhi hSL.1 hLS H.lowerParallel
  obtain ⟨PU,hPUlit,hPU⟩ := CauchyPhysicalNativeCells.exists_nativeParallel_refinementWithArcChartsAndLiteralParent U jU
    hρ.1 q.c₁_pos hC hSmall hdlo hdhi hSU.1 hUS H.upperParallel
  obtain ⟨NL,NU,hNL,hNU,hLB,hUB⟩ := d8ActualFixedWindow_nativeSpliceShortSourcesWithHeightBudgets
    DU DL hχL hχU hρ hR right
  have hy := d8ActualFixedWindow_centralHeights (ρ := ρ) DU DL hA hB hDepth hLower hUpper χ right
  obtain ⟨NC,hNC,hCB⟩ := UC.actual hp hy.1 hy.2.1.le hy.2.2 right hρ.1 hR
  let T : ∀ i, CauchyPhysicalNativeArcRefinement (M i)
    | .inl (false,false) => TL
    | .inl (false,true) => PL
    | .inl (true,false) => TU
    | .inl (true,true) => PU
    | .inr (some false) => CauchyPhysicalNativeCells.fromNativeHeightWithArcCharts NL H.lowerMiddle.symm
    | .inr (some true) => CauchyPhysicalNativeCells.fromNativeHeightWithArcCharts NU H.upperMiddle.symm
    | .inr none => CauchyPhysicalNativeCells.fromNativeHeightWithArcCharts NC H.centralMiddle.symm
  refine ⟨T,?_,?_,hNC,?_,?_,hLB,hUB,hCB⟩
  · intro tip
    cases tip
    · exact ⟨hTL,hPL⟩
    · exact ⟨hTU,hPU⟩
  · intro tip
    cases tip
    · exact hNL
    · exact hNU
  · intro par
    cases par
    · exact ⟨hTLlit,hTUlit⟩
    · exact ⟨hPLlit,hPUlit⟩
  · intro j
    cases j with
    | none => exact NC.length_le_scale
    | some tip =>
      cases tip
      · exact NL.length_le_scale
      · exact NU.length_le_scale

set_option maxHeartbeats 800000 in
theorem d8ActualStoppedLip_nativeRefinementsWithArcChartsAndLiteralRadialParentsAndHeightBudgets
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ}
    {ρ dlo dhi stopL stopU : ℝ}
    (U : PhysicalEndpointInverseCertificate A FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate B FL q.R q.S dlo dhi q.K)
    (DU : Chart q A (fun z => FU (z-A)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q B (fun z => FL (z-B)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : A.im = p 1) (hB : B.im = -(p 1)) (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀ : ℂ))).im) (hUpper : (U.Z (-(q.t₀ : ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R₀) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁)
    (hSL : stopL ∈ Icc (2*(q.C₁*ρ)) q.upper) (hSU : stopU ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (right : Bool) (M : D8StoppedLipParent → CauchyAnalyticSource) :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (L.Z (-(t : ℂ))).im = L.Z (-(t : ℂ))) →
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (U.Z (-(t : ℂ))).im = U.Z (-(t : ℂ))) →
    let w := d8AxisFixedWidth q
    let yL := (L.Z (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn U.Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := d8ActualOldHorizontalBank q L.Z false right ρ
    let xU := fun u => d8ActualOldHorizontalBank q U.Z true right ρ (-u)
    let gL := joinedPhysical lL rL aL w ρ right χ xL
    let gU := fun y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) xU (-y)
    let c := fun y => χ y+sideSign right*ρ
    D8StoppedLipLabelCarriers M L.Z U.Z ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL (-rU) (-lU) →
    let β := max (q.c₁/q.m) 1
    let Bvel := q.U/q.m
    let K := q.K*(1+Bvel^2)/q.m
    let BP := Bvel+(2/w)*((1+β)*R₀)
    let KP := K+(4/w)*(2*Bvel)+(15/w^2)*((1+β)*R₀)
    let spliceCap := R₀+((BP+1)*(3*w))*max ((2*KP/(1:ℝ)^2)*R₀) 1
    let turnCap := d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S+1
    let parNum := q.S/2+(d8LensTurnSpeedCap dlo*q.S)*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S
    ∃ centralCap > 0, ∃ T : ∀ i, CauchyPhysicalNativeArcRefinement (M i),
      (∀ tip : Bool, ((T (.inl (tip,false))).cells.count : ℝ) ≤ turnCap ∧
        ((T (.inl (tip,true))).cells.count : ℝ) ≤ parNum/(q.C₁*ρ)) ∧
      (∀ tip : Bool, ((T (.inr (some tip))).cells.count : ℝ) ≤ spliceCap/ρ) ∧
      ((T (.inr none)).cells.count : ℝ) ≤ centralCap/ρ ∧
      (∀ par : Bool,
        (T (.inl (false,par))).StoppedRadialLiteral L (endpointLensUpper false right) par ρ q.c₁ q.C₁ stopL ∧
        (T (.inl (true,par))).StoppedRadialLiteral U (endpointLensUpper true right) par ρ q.c₁ q.C₁ stopU) ∧
      (∀ j : Option Bool, 0 ≤ (T (.inr j)).length ∧ (T (.inr j)).length ≤ ρ) ∧
      CauchyPhysicalGraphHeightBudget (T (.inr (some false))).parentPoint gL
        (T (.inr (some false))).parentLength lL rL (BP+1) ∧
      CauchyPhysicalGraphHeightBudget (T (.inr (some true))).parentPoint gU
        (T (.inr (some true))).parentLength (-rU) (-lU) (BP+1) ∧
      (∃ Vc > 0, CauchyPhysicalGraphHeightBudget (T (.inr none)).parentPoint c
        (T (.inr none)).parentLength rL (-rU) Vc) := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c H
    β Bvel K BP KP spliceCap turnCap parNum
  let UC := d8ActualCentralNativeUniform hE₀ hX hR₀
  obtain ⟨T,hT,hS,hC,hRad,hLen,hLB,hUB,hCB⟩ :=
    d8ActualStoppedLip_nativeRefinementsWithUniformQuantitativeBudget hE₀ hX hR₀ UC hp U L DU DL hA hB hDepth
      hLower hUpper hρ hR hdlo hdhi hSmall hSL hSU right M hχL hχU H
  exact ⟨UC.countCap,UC.countCap_pos,T,hT,hS,hC,hRad,hLen,hLB,hUB,UC.speedCap,UC.speedCap_pos,hCB⟩

set_option maxHeartbeats 800000 in
theorem d8ActualStoppedLip_nativeRefinementsWithArcChartsAndLiteralRadialParents
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ}
    {ρ dlo dhi stopL stopU : ℝ}
    (U : PhysicalEndpointInverseCertificate A FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate B FL q.R q.S dlo dhi q.K)
    (DU : Chart q A (fun z => FU (z-A)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q B (fun z => FL (z-B)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : A.im = p 1) (hB : B.im = -(p 1)) (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀ : ℂ))).im) (hUpper : (U.Z (-(q.t₀ : ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R₀) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁)
    (hSL : stopL ∈ Icc (2*(q.C₁*ρ)) q.upper) (hSU : stopU ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (right : Bool) (M : D8StoppedLipParent → CauchyAnalyticSource) :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (L.Z (-(t : ℂ))).im = L.Z (-(t : ℂ))) →
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (U.Z (-(t : ℂ))).im = U.Z (-(t : ℂ))) →
    let w := d8AxisFixedWidth q
    let yL := (L.Z (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn U.Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := d8ActualOldHorizontalBank q L.Z false right ρ
    let xU := fun u => d8ActualOldHorizontalBank q U.Z true right ρ (-u)
    let gL := joinedPhysical lL rL aL w ρ right χ xL
    let gU := fun y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) xU (-y)
    let c := fun y => χ y+sideSign right*ρ
    D8StoppedLipLabelCarriers M L.Z U.Z ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL (-rU) (-lU) →
    let β := max (q.c₁/q.m) 1
    let Bvel := q.U/q.m
    let K := q.K*(1+Bvel^2)/q.m
    let BP := Bvel+(2/w)*((1+β)*R₀)
    let KP := K+(4/w)*(2*Bvel)+(15/w^2)*((1+β)*R₀)
    let spliceCap := R₀+((BP+1)*(3*w))*max ((2*KP/(1:ℝ)^2)*R₀) 1
    let turnCap := d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S+1
    let parNum := q.S/2+(d8LensTurnSpeedCap dlo*q.S)*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S
    ∃ centralCap > 0, ∃ T : ∀ i, CauchyPhysicalNativeArcRefinement (M i),
      (∀ tip : Bool, ((T (.inl (tip,false))).cells.count : ℝ) ≤ turnCap ∧
        ((T (.inl (tip,true))).cells.count : ℝ) ≤ parNum/(q.C₁*ρ)) ∧
      (∀ tip : Bool, ((T (.inr (some tip))).cells.count : ℝ) ≤ spliceCap/ρ) ∧
      ((T (.inr none)).cells.count : ℝ) ≤ centralCap/ρ ∧
      (∀ par : Bool,
        (T (.inl (false,par))).StoppedRadialLiteral L (endpointLensUpper false right) par ρ q.c₁ q.C₁ stopL ∧
        (T (.inl (true,par))).StoppedRadialLiteral U (endpointLensUpper true right) par ρ q.c₁ q.C₁ stopU) ∧
      (∀ j : Option Bool, 0 ≤ (T (.inr j)).length ∧ (T (.inr j)).length ≤ ρ) := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c H
    β Bvel K BP KP spliceCap turnCap parNum
  obtain ⟨cap,hcap,T,hT,hS,hC,hRad,hLen,_,_,_⟩ :=
    d8ActualStoppedLip_nativeRefinementsWithArcChartsAndLiteralRadialParentsAndHeightBudgets
      hE₀ hX hR₀ hp U L DU DL hA hB hDepth hLower hUpper hρ hR hdlo hdhi hSmall hSL hSU right M hχL hχU H
  exact ⟨cap,hcap,T,hT,hS,hC,hRad,hLen⟩

set_option maxHeartbeats 800000 in
theorem d8ActualStoppedLip_nativeRefinementsWithArcCharts
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ}
    {ρ dlo dhi stopL stopU : ℝ}
    (U : PhysicalEndpointInverseCertificate A FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate B FL q.R q.S dlo dhi q.K)
    (DU : Chart q A (fun z => FU (z-A)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q B (fun z => FL (z-B)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : A.im = p 1) (hB : B.im = -(p 1)) (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀ : ℂ))).im) (hUpper : (U.Z (-(q.t₀ : ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R₀) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁)
    (hSL : stopL ∈ Icc (2*(q.C₁*ρ)) q.upper) (hSU : stopU ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (right : Bool) (M : D8StoppedLipParent → CauchyAnalyticSource) :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (L.Z (-(t : ℂ))).im = L.Z (-(t : ℂ))) →
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (U.Z (-(t : ℂ))).im = U.Z (-(t : ℂ))) →
    let w := d8AxisFixedWidth q
    let yL := (L.Z (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn U.Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := d8ActualOldHorizontalBank q L.Z false right ρ
    let xU := fun u => d8ActualOldHorizontalBank q U.Z true right ρ (-u)
    let gL := joinedPhysical lL rL aL w ρ right χ xL
    let gU := fun y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) xU (-y)
    let c := fun y => χ y+sideSign right*ρ
    D8StoppedLipLabelCarriers M L.Z U.Z ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL (-rU) (-lU) →
    let β := max (q.c₁/q.m) 1
    let Bvel := q.U/q.m
    let K := q.K*(1+Bvel^2)/q.m
    let BP := Bvel+(2/w)*((1+β)*R₀)
    let KP := K+(4/w)*(2*Bvel)+(15/w^2)*((1+β)*R₀)
    let spliceCap := R₀+((BP+1)*(3*w))*max ((2*KP/(1:ℝ)^2)*R₀) 1
    let turnCap := d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S+1
    let parNum := q.S/2+(d8LensTurnSpeedCap dlo*q.S)*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S
    ∃ centralCap > 0, ∃ T : ∀ i, CauchyPhysicalNativeArcRefinement (M i),
      (∀ tip : Bool, ((T (.inl (tip,false))).cells.count : ℝ) ≤ turnCap ∧
        ((T (.inl (tip,true))).cells.count : ℝ) ≤ parNum/(q.C₁*ρ)) ∧
      (∀ tip : Bool, ((T (.inr (some tip))).cells.count : ℝ) ≤ spliceCap/ρ) ∧
      ((T (.inr none)).cells.count : ℝ) ≤ centralCap/ρ := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c H
    β Bvel K BP KP spliceCap turnCap parNum
  obtain ⟨cap,hcap,T,hT,hS,hC,_,_⟩ :=
    d8ActualStoppedLip_nativeRefinementsWithArcChartsAndLiteralRadialParents
      hE₀ hX hR₀ hp U L DU DL hA hB hDepth hLower hUpper hρ hR hdlo hdhi hSmall hSL hSU right M hχL hχU H
  exact ⟨cap,hcap,T,hT,hS,hC⟩

/- Backwards-compatible geometric projection of the exact same
native cells, counts, and physical parent refinements. -/
set_option maxHeartbeats 800000 in
theorem d8ActualStoppedLip_nativeRefinements
    {C E₀ X R₀ : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ}
    {ρ dlo dhi stopL stopU : ℝ}
    (U : PhysicalEndpointInverseCertificate A FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate B FL q.R q.S dlo dhi q.K)
    (DU : Chart q A (fun z => FU (z-A)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q B (fun z => FL (z-B)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : A.im = p 1) (hB : B.im = -(p 1)) (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀ : ℂ))).im) (hUpper : (U.Z (-(q.t₀ : ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R₀) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁)
    (hSL : stopL ∈ Icc (2*(q.C₁*ρ)) q.upper) (hSU : stopU ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (right : Bool) (M : D8StoppedLipParent → CauchyAnalyticSource) :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (L.Z (-(t : ℂ))).im = L.Z (-(t : ℂ))) →
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (U.Z (-(t : ℂ))).im = U.Z (-(t : ℂ))) →
    let w := d8AxisFixedWidth q
    let yL := (L.Z (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn U.Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := d8ActualOldHorizontalBank q L.Z false right ρ
    let xU := fun u => d8ActualOldHorizontalBank q U.Z true right ρ (-u)
    let gL := joinedPhysical lL rL aL w ρ right χ xL
    let gU := fun y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) xU (-y)
    let c := fun y => χ y+sideSign right*ρ
    D8StoppedLipLabelCarriers M L.Z U.Z ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL (-rU) (-lU) →
    let β := max (q.c₁/q.m) 1
    let Bvel := q.U/q.m
    let K := q.K*(1+Bvel^2)/q.m
    let BP := Bvel+(2/w)*((1+β)*R₀)
    let KP := K+(4/w)*(2*Bvel)+(15/w^2)*((1+β)*R₀)
    let spliceCap := R₀+((BP+1)*(3*w))*max ((2*KP/(1:ℝ)^2)*R₀) 1
    let turnCap := d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S+1
    let parNum := q.S/2+(d8LensTurnSpeedCap dlo*q.S)*d8LensSubdivisionRadiusWeight dlo dhi q.K q.S
    ∃ centralCap > 0, ∃ T : ∀ i, CauchyPhysicalNativeCells (M i),
      (∀ tip : Bool, ((T (.inl (tip,false))).count : ℝ) ≤ turnCap ∧
        ((T (.inl (tip,true))).count : ℝ) ≤ parNum/(q.C₁*ρ)) ∧
      (∀ tip : Bool, ((T (.inr (some tip))).count : ℝ) ≤ spliceCap/ρ) ∧
      ((T (.inr none)).count : ℝ) ≤ centralCap/ρ := by
  classical
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c H
    β Bvel K BP KP spliceCap turnCap parNum
  obtain ⟨cap,hcap,T,hT,hS,hC⟩ := d8ActualStoppedLip_nativeRefinementsWithArcCharts hE₀ hX hR₀ hp U L DU DL hA hB hDepth
    hLower hUpper hρ hR hdlo hdhi hSmall hSL hSU right M hχL hχU H
  exact ⟨cap,hcap,(fun i => (T i).cells),hT,hS,hC⟩

end Nuttall.DeficitI
