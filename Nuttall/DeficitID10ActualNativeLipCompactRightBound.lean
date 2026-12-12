import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitICauchyActualIndexedLipModelCarrier
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI

open Complex Set Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation
open LensHorizontalOverlap LensEndpointActualLift LensActualEndpointSupport LensGlobalBlend

open RightStripBoundary

noncomputable section
set_option autoImplicit false

private theorem actual_native_refinement_parent_isCompact
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A) :
    IsCompact A.closedSource := by
  rw [← W.cells.carrier]
  apply isCompact_iUnion
  intro i
  let B := W.cells.source i
  have h := W.chart i
  have hCont : ContinuousOn B.point B.support := by
    have hAux : ContinuousOn (fun s => W.parentPoint (W.start i+s)) B.support := by
      intro s hs
      have hs' : s∈Icc 0 W.length := h.support ▸ hs
      exact (h.shortData.curveDeriv s hs').continuousAt.continuousWithinAt
    exact hAux.congr (fun s hs => h.point hs)
  have hComp : IsCompact B.support := h.support.symm ▸ isCompact_Icc
  have hImage := hComp.image_of_continuousOn hCont
  change IsCompact B.closedSource
  rw [CauchyAnalyticSource.closedSource,hImage.isClosed.closure_eq]
  exact hImage

set_option maxHeartbeats 2800000 in
theorem D10ActualNativeGeometry.lip_isCompact_and_common_right_bound
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool → ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hDepth : Q.V*Q.S ≤ p 1) :
    let E := J.contour.E
    let χ := supportCut p X
    (∀ bank, IsCompact (J.contour.Lip bank)) ∧
    ∃ Xgeom : ℝ,
      (∀ tip, (E tip).chart.tip.re+max Q.R (E tip).ρ ≤ Xgeom) ∧
      (∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
        d8ActualStoppedLensMiddleAbscissa E Q ρ χ true y ≤ Xgeom) := by
  intro E χ
  have hUpper : Q.upper < Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
  have hc : 0 < Q.C₁ := by linarith only [Q.c₁_pos,hSmall]
  have hCollar (tip bank : Bool) : IsCompact (d8StoppedCollarCarrier E tip bank) := by
    let D := (J.frame tip).D
    let j := endpointLensUpper tip bank
    let start := ((E tip).collar j).start
    let stop : ℝ := if tip then J.stopU bank else J.stopL bank
    have hs := (J.frame tip).bank bank
    have hStop : stop < Q.S := by
      cases tip
      · exact (J.stops bank).1.2.trans hUpper
      · exact (J.stops bank).2.2.trans hUpper
    have hLo : 2*(Q.C₁*ρ) ≤ stop := by
      cases tip
      · exact (J.stopLower bank).1
      · exact (J.stopLower bank).2
    have hCont : ContinuousOn (D.Z ∘ lensRay j) (Icc start (Q.C₁*ρ)) := by
      intro t ht
      have htM : lensRay j t ∈ modelSupport ρ Q.c₁ Q.C₁ start stop j :=
        Or.inl (Or.inl ⟨t,ht,rfl⟩)
      have htN := (modelSupport_slit_radius j hρ Q.c₁_pos hc hSmall
        hs.1 hs.2.1.le hLo _ htM).2.2.trans_lt hStop
      have htB : lensRay j t ∈ ball (0:ℂ) Q.S := by
        simpa only [mem_ball,dist_zero_right] using htN
      exact ((D.first _ (ball_subset_closedBall htB)).1.continuousAt.comp
        (lensRay_jet j t).1.continuousAt).continuousWithinAt
    rw [d8StoppedCollarCarrier_eq_radial_image E tip bank (J.frame tip).Z_eq
      ((J.frame tip).collarStop j),← Set.image_comp]
    exact isCompact_Icc.image_of_continuousOn hCont
  have hLip (bank : Bool) : IsCompact (J.contour.Lip bank) := by
    change IsCompact (J.Lip bank)
    rw [J.lip_eq bank]
    exact ((hCollar false bank).union (hCollar true bank)).union
      (isCompact_iUnion fun k => actual_native_refinement_parent_isCompact (J.R bank k))
  refine ⟨hLip,?_⟩
  let C₀ := (E false).chart.tip.re+max Q.R (E false).ρ
  let C₁ := (E true).chart.tip.re+max Q.R (E true).ρ
  obtain ⟨B,hB⟩ := ((hLip true).image Complex.continuous_re).bddAbove
  refine ⟨max (max C₀ C₁) B,?_ ,?_⟩
  · intro tip
    cases tip
    · exact (le_max_left C₀ C₁).trans (le_max_left _ _)
    · exact (le_max_right C₀ C₁).trans (le_max_left _ _)
  · intro y hy
    have hA : (E true).chart.tip.im = p 1 := congrArg Complex.im (J.frame true).center
    have hB₀ : (E false).chart.tip.im = -(p 1) := congrArg Complex.im (J.frame false).center
    have hData := d8ActualFixedWindow_middleData (ρ:=ρ) (J.frame true).C (J.frame false).C
      hA hB₀ hDepth χ true
    have hCarrier := (J.labels true).physical_lip_union_eq_model_middle hData E
      (J.frame false).Z_eq (J.frame true).Z_eq ((J.frame false).collarStop _)
      ((J.frame true).collarStop _)
    have hFun : (fun tip : Bool => (J.frame tip).D.Z) =
        (fun tip : Bool => (E tip).chart.Z) :=
      funext (fun tip => (J.frame tip).Z_eq.symm)
    rw [hFun] at hCarrier
    have hy' : y ∈ Icc
        (((E false).chart.Z (-(Q.t₀:ℂ))).im+d8AxisFixedWidth Q)
        (-(((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im+d8AxisFixedWidth Q)) := by
      simp only [d8ActualStoppedLensSeam, Bool.false_eq_true, if_false, if_true,neg_add_rev,
        sub_eq_add_neg] at hy ⊢
      simpa only [add_comm] using hy
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ true
    have hz : graphPoint g y ∈ J.contour.Lip true := by
      change graphPoint g y ∈ J.Lip true
      rw [J.lip_eq true]
      change graphPoint g y ∈ (d8StoppedCollarCarrier E false true ∪
        d8StoppedCollarCarrier E true true) ∪ ⋃ j, (J.N true j).closedSource
      rw [hCarrier]
      exact Or.inr ⟨y,hy',rfl⟩
    have hRe : (graphPoint g y).re = g y := by simp [graphPoint,Complex.mul_re]
    have hle : (graphPoint g y).re ≤ B := hB ⟨graphPoint g y,hz,rfl⟩
    rw [hRe] at hle
    exact hle.trans (le_max_right _ _)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.lip_isCompact_and_common_right_bound
