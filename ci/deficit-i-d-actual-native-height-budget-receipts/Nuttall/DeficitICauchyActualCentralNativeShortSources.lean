import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts
import Nuttall.DeficitICauchyActualCentralRegularGraph
import Nuttall.DeficitICauchyActualNativeShortRadialSources
import Nuttall.DeficitICauchyScaledSubdivisionBlocks

/-! The true central piece has exact native short sources and
diagonal normal escape. The bound is uniform on the actual B
phase parameter family, with no extra central regularity assumed. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds

namespace Nuttall.DeficitI

structure D8NativeCentralCells (γ : ℝ → ℂ) (a b ρ : ℝ) where
  count : ℕ
  length : ℝ
  length_le_scale : 0 ≤ length ∧ length ≤ ρ
  source : Fin count → CauchyAnalyticSource
  support : ∀ i, (source i).support = Icc 0 length
  carrier : (⋃ i, (source i).closedSource) = γ '' Icc a b
  injective : ∀ i, InjOn (source i).point (source i).support
  ownNormalMiss : ∀ i s, s ∈ (source i).support →
    ∀ h : ℝ, h ≠ 0 → (source i).point s+(h : ℂ)*I*(source i).tangent s ∉ (source i).closedSource
  finiteContacts : ∀ i j, i ≠ j → ((source i).closedSource ∩ (source j).closedSource).Finite
  parentPoint : ℝ → ℂ
  parentTangent : ℝ → ℂ
  parentLength : ℝ
  curvature : ℝ
  offset : Fin count → ℝ
  parentCarrier : parentPoint '' Icc 0 parentLength = γ '' Icc a b
  cellChart : ∀ i, CauchyNativeParentArcCell (source i) parentPoint parentTangent
    parentLength (offset i) curvature length

/-- Same actual central graph as the stopped lip, native arclength
cells of size at most ρ, exact image union and own normal avoidance.
This applies to the actual central interval rL..−rU produced by D's
fixed-window height theorem, with a uniform O(1/ρ) count. -/
theorem d8ActualCentralTranslate_nativeShortSourcesWithHeightBudget
    {C E X R₀ : ℝ} (hE : 0 ≤ E) (hX : RightAnchor C E X) (hR₀ : 0 < R₀) :
    ∃ cap > 0, ∃ V₀ > 0, ∀ {p : PhaseParameterVector}, p ∈ saddleParamDomain C E →
      ∀ {l r : ℝ}, -(p 1) < l → l ≤ r → r < p 1 →
      ∀ (right : Bool) {ρ : ℝ}, 0 < ρ → ρ ≤ R₀ →
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      let G := fun y => χ y+sideSign right*ρ
      ∃ N : D8NativeCentralCells (graphPoint G) l r ρ,
        (N.count : ℝ) ≤ cap/ρ ∧ CauchyPhysicalGraphHeightBudget N.parentPoint G N.parentLength l r V₀ := by
  obtain ⟨B₁,hB₁,B₂,hB₂,H⟩ := d8ActualCentralTranslate_uniform_regularGraph hE hX
  let Lmax := (B₁+1)*(2*endpointRMax C)
  let κ := 2*B₂/(1:ℝ)^2
  let cap := R₀+Lmax*max (κ*R₀) 1
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hRL : 0 ≤ Lmax := by unfold Lmax; positivity [endpointRMax_pos C]
  have hcap : 0 < cap := add_pos_of_pos_of_nonneg hR₀
    (mul_nonneg hRL ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_right _ _)))
  refine ⟨cap,hcap,B₁+1,by linarith only [hB₁],?_⟩
  intro p hp l r hl hlr hr right ρ hρ hρR χ G
  let ψ := graphPoint G
  let V (y : ℝ) := ((deriv G y : ℝ) : ℂ)+Complex.I
  let W (y : ℝ) := ((deriv (deriv G) y : ℝ) : ℂ)
  have D : CauchyRegularCurveData ψ V W (-(p 1)) l r (p 1) 1 B₂ (B₁+1) :=
    H hp hl hlr hr right ρ
  let L := cauchyCurveArclength V l r
  let γ := cauchyCurveArclengthParam ψ V l (-(p 1)) (p 1)
  let v := cauchyCurveArclengthTangent V l (-(p 1)) (p 1)
  let κρ := cauchyArcScaleCurvature κ ρ
  have hA : CauchyBoundedCurvatureArcData γ v κ L := D.arclengthParam
  have hL : 0 ≤ L := hA.toFiniteArcData.length_nonneg
  have hP := saddleParamDomain_inputs hE hp
  have hWidth : r-l ≤ 2*endpointRMax C := by
    linarith only [hP.2.2.1,hl,hr]
  have hLen : L ≤ Lmax := D.length_bounds.2.trans
    (mul_le_mul_of_nonneg_left hWidth (by linarith only [hB₁]))
  have hψ : InjOn ψ (Icc l r) := by
    intro s hs t ht he
    simpa [ψ,graphPoint,Complex.mul_im] using congrArg Complex.im he
  have hγ : InjOn γ (Icc 0 L) := by
    intro s hs t ht he
    exact D.inverse_strictMonoOn.injOn hs ht (hψ (D.inverse_mem hs) (D.inverse_mem ht) he)
  let T : D8NativeShortSubdivision γ v κρ L :=
    d8NativeShortSubdivision_of_existing hL hγ
      (fun i => cauchyArcSubdivision_pieces (hA.scaleSubdivision_curvature ρ) i)
  let N : D8NativeCentralCells ψ l r ρ :=
    { count := cauchyArcSubdivision_count κρ L
      length := cauchyArcSubdivision_length κρ L
      length_le_scale := ⟨cauchyArcSubdivision_length_nonneg κρ hL,
        cauchyArcScaleSubdivision_length_le κ hρ hL⟩
      source := T.source
      support := T.support
      carrier := T.carrier.trans D.arclengthParam_image
      injective := T.injective
      ownNormalMiss := T.ownNormalMiss
      finiteContacts := T.finiteContacts
      parentPoint := γ
      parentTangent := v
      parentLength := L
      curvature := κρ
      offset := cauchyArcSubdivision_start κρ L
      parentCarrier := D.arclengthParam_image
      cellChart := T.cellChart }
  exact ⟨N,cauchyArcScaleSubdivision_count_le hκ hL hρ hρR hLen,D.physicalGraphHeightBudget⟩

theorem d8ActualCentralTranslate_nativeShortSources
    {C E X R₀ : ℝ} (hE : 0 ≤ E) (hX : RightAnchor C E X) (hR₀ : 0 < R₀) :
    ∃ cap > 0, ∀ {p : PhaseParameterVector}, p ∈ saddleParamDomain C E →
      ∀ {l r : ℝ}, -(p 1) < l → l ≤ r → r < p 1 →
      ∀ (right : Bool) {ρ : ℝ}, 0 < ρ → ρ ≤ R₀ →
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      let G := fun y => χ y+sideSign right*ρ
      ∃ N : D8NativeCentralCells (graphPoint G) l r ρ, (N.count : ℝ) ≤ cap/ρ := by
  obtain ⟨cap,hcap,_,_,H⟩ := d8ActualCentralTranslate_nativeShortSourcesWithHeightBudget hE hX hR₀
  refine ⟨cap,hcap,?_⟩
  intro p hp l r hl hlr hr right ρ hρ hρR χ G
  obtain ⟨N,hN,_⟩ := H hp hl hlr hr right hρ hρR
  exact ⟨N,hN⟩

end Nuttall.DeficitI
