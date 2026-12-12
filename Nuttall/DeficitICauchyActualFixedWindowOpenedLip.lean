import Nuttall.DeficitICauchyActualParallelFixedWindowStop
import Nuttall.DeficitICauchyFixedWindowMiddleCarrier
import Nuttall.DeficitILensOpenedLipWalkCoverage

/-! One actual opened lip with its two parallel arms clipped at
the true fixed-window seams. The checked C walk is used unchanged:
the lower radial walk runs forward, the upper one backwards. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend Nuttall.DeficitI.LensActualEndpointSupport

namespace Nuttall.DeficitI

/-- Closed support of an actual opened lip, with the two attained
radial stops and the three literal middle height pieces. Both stops
are inside the certified radial band. The only external start inputs
are the true Airy exit radii, already available from the C local
certificate. This theorem does not assemble the circles or rays. -/
theorem d8ActualFixedWindow_openedLipWalk
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    {b ρ startL startU : ℝ}
    (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1) (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    (hA : A.im = b) (hB : B.im = -b) (hDepth : q.V*q.S ≤ b)
    (χ : ℝ → ℝ)
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (W (-(t : ℂ))).im = W (-(t : ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hStartL : startL ≤ q.C₁*ρ) (hStartU : startU ≤ q.C₁*ρ) (right : Bool) :
    let w := d8AxisFixedWidth q
    let yL := (W (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := d8ActualOldHorizontalBank q W false right ρ
    let xU := fun u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let gL := joinedPhysical lL rL aL w ρ right χ xL
    let gU := fun y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) xU (-y)
    let c := fun y => χ y+sideSign right*ρ
    let G := d8LipMiddleAbscissa rL (-rU) gL c gU
    let lower := W ∘ lensTransition ρ q.c₁ q.C₁ (endpointLensUpper false right)
    let upper := Z ∘ lensTransition ρ q.c₁ q.C₁ (endpointLensUpper true right)
    ∃ stopL stopU : ℝ,
      (stopL ∈ Ioo q.lower q.upper ∧ 2*(q.C₁*ρ) < stopL ∧
        W (lensHorizontal (q.c₁*ρ) (endpointLensUpper false right) stopL) = graphPoint gL lL) ∧
      (stopU ∈ Ioo q.lower q.upper ∧ 2*(q.C₁*ρ) < stopU ∧
        Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper true right) stopU) = graphPoint gU (-lU)) ∧
      openedLipWalk lower (graphPoint G) upper startL stopL lL (-lU) startU stopU ''
        Icc 0 ((stopL-startL)+((-lU)-lL)+(stopU-startU)) =
        ((W '' modelSupport ρ q.c₁ q.C₁ startL stopL (endpointLensUpper false right)) ∪
          (((graphPoint gL '' Icc lL rL) ∪ (graphPoint c '' Icc rL (-rU))) ∪
            (graphPoint gU '' Icc (-rU) (-lU)))) ∪
          (Z '' modelSupport ρ q.c₁ q.C₁ startU stopU (endpointLensUpper true right)) := by
  intro w yL yU lL aL rL lU aU rU xL xU gL gU c G lower upper
  obtain ⟨stopL,hL,_⟩ := d8ActualLower_fixedWindowParallelStop DL hχL hρ hSmall right
  obtain ⟨stopU,hU,_⟩ := d8ActualUpper_fixedWindowParallelStop DU hχU hρ hSmall right
  have H : D8LipMiddleData gL c gU lL rL (-rU) (-lU) :=
    d8ActualFixedWindow_middleData (ρ := ρ) DU DL hA hB hDepth χ right
  have hY : lL < -lU :=
    H.lower_order.trans_lt (H.middle_order.trans_le H.upper_order)
  have hE₁ : G lL = gL lL := H.restrictions.1 ⟨le_rfl,H.lower_order⟩
  have hE₂ : G (-lU) = gU (-lU) := H.restrictions.2.2 ⟨H.upper_order,le_rfl⟩
  have hPtL : graphPoint gL lL = graphPoint G lL := by simp only [graphPoint,hE₁]
  have hPtU : graphPoint gU (-lU) = graphPoint G (-lU) := by simp only [graphPoint,hE₂]
  have hJL : W (lensHorizontal (q.c₁*ρ) (endpointLensUpper false right) stopL) =
      graphPoint G lL := hL.2.2.trans hPtL
  have hJU : Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper true right) stopU) =
      graphPoint G (-lU) := hU.2.2.trans hPtU
  have hStopL : 2*(q.C₁*ρ) ≤ stopL := hL.2.1.le
  have hStopU : 2*(q.C₁*ρ) ≤ stopU := hU.2.1.le
  have hWalk := actual_opened_lip_walk_image right W Z G hρ.1 q.c₁_pos hSmall
    hStartL hStopL hStartU hStopU hY hJL hJU
  have hM :
      graphPoint G '' Icc lL (-lU) =
        ((graphPoint gL '' Icc lL rL) ∪ (graphPoint c '' Icc rL (-rU))) ∪
           (graphPoint gU '' Icc (-rU) (-lU)) := H.image_union
  dsimp only at hWalk
  rw [hM] at hWalk
  exact ⟨stopL,stopU,hL,hU,hWalk⟩

end Nuttall.DeficitI
