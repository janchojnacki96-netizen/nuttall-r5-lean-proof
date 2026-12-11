import Nuttall.DeficitICauchyActualNativeMiddleSources
import Nuttall.DeficitICauchyNativeEndpointLipSources
import Nuttall.DeficitICauchyActualFixedWindowOpenedLip
import Nuttall.DeficitICauchyDirectedStoppedContour

/-! The exact bank cover consumed by the directed stopped-contour
interface. Both actual native collars are already frame sources;
the seven continuation parents contain no second copy of a collar. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend Nuttall.DeficitI.LensActualEndpointSupport
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds

namespace Nuttall.DeficitI

/-- The four radial continuation parents (tip × turn/parallel),
plus the three original-height middle parents. -/
abbrev D8StoppedLipParent := (Bool × Bool) ⊕ Option Bool

def d8StoppedLipParent_direction : D8StoppedLipParent → D8StoppedContinuationDirection
  | .inl (tip,_) => .radial tip
  | .inr _ => .height

/-- Exact actual bank cover from the same physical chart, endpoint
frames and finite guard geometry already chosen by C and D.
The old collars are read from the two genuine frame supports, and
the seven continuation sources carry their true original arclength. -/
theorem d8ActualStoppedLip_nativeSourceCover
    {C E₀ X : ℝ} (hE₀ : 0 ≤ E₀) (hX : RightAnchor C E₀ X)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ} {ρ dlo dhi : ℝ}
    (U : PhysicalEndpointInverseCertificate A FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate B FL q.R q.S dlo dhi q.K)
    (DU : Chart q A (fun z => FU (z-A)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q B (fun z => FL (z-B)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : A.im = p 1) (hB : B.im = -(p 1)) (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (L.Z (-(q.t₀ : ℂ))).im)
    (hUpper : (U.Z (-(q.t₀ : ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁)
    (E : Bool → CauchyLensEndpointAssemblyData) (right : Bool)
    (hZL : (E false).chart.Z = L.Z) (hZU : (E true).chart.Z = U.Z)
    (hρL : (E false).ρ = ρ) (hρU : (E true).ρ = ρ)
    (hStopL : ((E false).collar (endpointLensUpper false right)).stop = q.C₁*ρ)
    (hStopU : ((E true).collar (endpointLensUpper true right)).stop = q.C₁*ρ) :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X;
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
    let G := d8LipMiddleAbscissa rL (-rU) gL c gU
    let jL := endpointLensUpper false right
    let jU := endpointLensUpper true right
    let startL := ((E false).collar jL).start
    let startU := ((E true).collar jU).start
    let lower := L.Z ∘ lensTransition ρ q.c₁ q.C₁ jL
    let upper := U.Z ∘ lensTransition ρ q.c₁ q.C₁ jU
    ∃ stopL stopU : ℝ, ∃ M : D8StoppedLipParent → CauchyAnalyticSource,
      stopL ∈ Ioo q.lower q.upper ∧ stopU ∈ Ioo q.lower q.upper ∧
      (∀ j, InjOn (M j).point (M j).support) ∧
      openedLipWalk lower (graphPoint G) upper startL stopL lL (-lU) startU stopU ''
        Icc 0 ((stopL-startL)+((-lU)-lL)+(stopU-startU)) =
        ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
          ⋃ j, (M j).closedSource) := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c G jL jU startL startU lower upper
  have hStartL : startL ≤ q.C₁*ρ := by
    have H := ((E false).collar jL).regular.ordered
    rwa [hStopL] at H
  have hStartU : startU ≤ q.C₁*ρ := by
    have H := ((E true).collar jU).regular.ordered
    rwa [hStopU] at H
  obtain ⟨stopL,stopU,hSL,hSU,hWalk⟩ :=
    d8ActualFixedWindow_openedLipWalk DU DL hA hB hDepth χ hχL hχU hρ hSmall hStartL hStartU right
  obtain ⟨MM,_,_,_,hInjM,hMid⟩ :=
    d8ActualFixedWindow_nativeMiddleSources hE₀ hX hp DU DL hA hB hDepth hLower hUpper hρ right hχL hχU
  have hMidData : D8LipMiddleData gL c gU lL rL (-rU) (-lU) :=
    d8ActualFixedWindow_middleData (ρ := ρ) DU DL hA hB hDepth χ right
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hSup : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hStopL' : ((E false).collar jL).stop = q.C₁*(E false).ρ :=
    hStopL.trans (congrArg (fun r : ℝ => q.C₁*r) hρL).symm
  have hStopU' : ((E true).collar jU).stop = q.C₁*(E true).ρ :=
    hStopU.trans (congrArg (fun r : ℝ => q.C₁*r) hρU).symm
  have hEndL : 2*(q.C₁*(E false).ρ) < stopL := by
    rw [hρL]
    exact hSL.2.1
  have hEndU : 2*(q.C₁*(E true).ρ) < stopU := by
    rw [hρU]
    exact hSU.2.1
  obtain ⟨ML,_,_,hInjL,hUnionL⟩ := L.nativeEndpointLipSources (E false) hZL jL
    q.c₁_pos hC hSmall hdlo hdhi hStopL' hEndL (hSL.1.2.trans hSup)
  obtain ⟨MU,_,_,hInjU,hUnionU⟩ := U.nativeEndpointLipSources (E true) hZU jU
    q.c₁_pos hC hSmall hdlo hdhi hStopU' hEndU (hSU.1.2.trans hSup)
  have hCollarL : ((E false).analyticSource (.inr (some jL))).closedSource =
      d8StoppedCollarCarrier E false right := (E false).collar_closedSource jL
  have hCollarU : ((E true).analyticSource (.inr (some jU))).closedSource =
      d8StoppedCollarCarrier E true right := (E true).collar_closedSource jU
  rw [hCollarL] at hUnionL
  rw [hCollarU] at hUnionU
  have hRhoModelL : L.Z '' modelSupport (E false).ρ q.c₁ q.C₁ startL stopL jL =
      L.Z '' modelSupport ρ q.c₁ q.C₁ startL stopL jL :=
    congrArg (fun r : ℝ => L.Z '' modelSupport r q.c₁ q.C₁ startL stopL jL) hρL
  have hRhoModelU : U.Z '' modelSupport (E true).ρ q.c₁ q.C₁ startU stopU jU =
      U.Z '' modelSupport ρ q.c₁ q.C₁ startU stopU jU :=
    congrArg (fun r : ℝ => U.Z '' modelSupport r q.c₁ q.C₁ startU stopU jU) hρU
  have hUnionL' := hUnionL.trans hRhoModelL
  have hUnionU' := hUnionU.trans hRhoModelU
  let M : D8StoppedLipParent → CauchyAnalyticSource
    | .inl (false,j) => ML j
    | .inl (true,j) => MU j
    | .inr j => MM j
  refine ⟨stopL,stopU,M,hSL.1,hSU.1,?_,?_⟩
  · intro j
    rcases j with ⟨tip,k⟩|k
    · cases tip
      · exact hInjL k
      · exact hInjU k
    · exact hInjM k
  · have hRest : (⋃ j, (M j).closedSource) =
        (((⋃ j, (ML j).closedSource) ∪ (⋃ j, (MU j).closedSource)) ∪ ⋃ j, (MM j).closedSource) := by
      ext z
      constructor
      · intro hz
        obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        rcases j with ⟨tip,k⟩|k
        · cases tip
          · exact Or.inl (Or.inl (mem_iUnion_of_mem k hj))
          · exact Or.inl (Or.inr (mem_iUnion_of_mem k hj))
        · exact Or.inr (mem_iUnion_of_mem k hj)
      · rintro ((hRadL|hRadU)|hMM)
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hRadL
          exact mem_iUnion_of_mem (.inl (false,j)) hj
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hRadU
          exact mem_iUnion_of_mem (.inl (true,j)) hj
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hMM
          exact mem_iUnion_of_mem (.inr j) hj
    have hMidUnion : ((graphPoint gL '' Icc lL rL) ∪ (graphPoint c '' Icc rL (-rU))) ∪
        (graphPoint gU '' Icc (-rU) (-lU)) = ⋃ j, (MM j).closedSource :=
      hMidData.image_union.symm.trans hMid.symm
    dsimp only at hWalk
    rw [hWalk,hMidUnion,←hUnionL',←hUnionU',hRest]
    ext z
    simp only [Set.mem_union]
    tauto

end Nuttall.DeficitI
