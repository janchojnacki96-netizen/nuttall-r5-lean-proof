import Nuttall.DeficitID10ActualNativeGeometry
import Nuttall.DeficitICauchyActualMiddlePhysicalDisplacement
import Nuttall.DeficitICauchyActualStoppedH

/-! Literal closed middle seams of the actual stopped selector.
The middle-band and displacement estimates are the checked fixed-window
ones evaluated on the very same retained endpoints of J. -/
namespace Nuttall.DeficitI

open Complex Set LensCommonCollar LensHorizontalOverlap LensEndpointActualLift
open RightStripBoundary TruncatedDeformation

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 2300000 in
/-- The B927 middle-band premise, including the two actual closed seam
endpoints and the order of those seams. No middle chart is selected
here; both forward certificates are the corresponding fields of J. -/
theorem D10ActualNativeGeometry.closed_middle_height_and_displacement
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hDepth : Q.V*Q.S ≤ p 1) (hρ : ρ ∈ Ioc 0 Q.ρmax) :
    let E := fun tip => (J.frame tip).E
    let χ := supportCut p X
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    yL ≤ yU ∧ ∀ y ∈ Icc yL yU, y ∈ Icc (-(p 1)) (p 1) ∧
      ∀ bank : Bool, |g bank y-χ y| ≤ (max (Q.c₁/Q.m) 1)*ρ := by
  intro E χ g yL yU
  let Z := fun t : Bool => (E t).chart.Z
  have C (t : Bool) : Chart Q (E t).chart.tip
      (d10FrameMap p t (E t).chart.tip) (d10FrameDeriv p t (E t).chart.tip)
      (d10FrameSecond p t (E t).chart.tip) (Z t) (J.frame t).D.Z₁ (sideSign t) := by
    change Chart Q (J.frame t).E.chart.tip (d10FrameMap p t (J.frame t).E.chart.tip)
      (d10FrameDeriv p t (J.frame t).E.chart.tip) (d10FrameSecond p t (J.frame t).E.chart.tip)
      (J.frame t).E.chart.Z (J.frame t).D.Z₁ (sideSign t)
    rw [(J.frame t).Z_eq]
    exact (J.frame t).C
  have hA : (E true).chart.tip.im = p 1 := congrArg Complex.im (J.frame true).center
  have hB : (E false).chart.tip.im = -(p 1) := congrArg Complex.im (J.frame false).center
  have hAxis (tip : Bool) (t : ℝ) (ht : t ∈ Icc Q.t₀ Q.t₁) :
      graphPoint χ (Z tip (-(t:ℂ))).im = Z tip (-(t:ℂ)) := by
    change graphPoint (supportCut p X) ((J.frame tip).E.chart.Z (-(t:ℂ))).im =
      (J.frame tip).E.chart.Z (-(t:ℂ))
    rw [(J.frame tip).Z_eq]
    exact (J.frame tip).axisGraph t ht
  have hL : yL = d10NativeFixedStart Q Z false := rfl
  have hU : yU = -d10NativeFixedStart Q Z true := by
    change d8ActualStoppedLensSeam E Q true = -d10NativeFixedStart Q Z true
    simp only [d8ActualStoppedLensSeam, d10NativeFixedStart, d10NativeFixedEdge,
      if_true, Z, neg_add, sub_eq_add_neg]
  obtain ⟨_,_,hBand⟩ := d8ActualFixedWindow_axis_anchors_and_middle_band (C true) (C false) hA hB
  have hSplice := d8ActualFixedWindow_middleData (ρ:=ρ) (C true) (C false) hA hB hDepth χ false
  have hOrd : yL ≤ yU := by
    rw [hL,hU]
    exact hSplice.lower_order.trans (hSplice.middle_order.le.trans hSplice.upper_order)
  have hDisp := d8ActualFixedWindow_middle_displacement (C true) (C false) hA hB hDepth
    (hAxis false) (hAxis true) hρ
  refine ⟨hOrd,?_⟩
  intro y hy
  have hy' : y ∈ Icc (d10NativeFixedStart Q Z false) (-d10NativeFixedStart Q Z true) := by
    simpa only [hL,hU] using hy
  have hY := hBand hy'
  have hInside : y ∈ Icc (-(p 1)) (p 1) := by
    have hD : 0 ≤ Q.my*Q.t₀ := mul_nonneg Q.my_pos.le Q.t₀_pos.le
    exact ⟨by linarith only [hY.1,hD],by linarith only [hY.2,hD]⟩
  exact ⟨hInside,fun bank => (hDisp bank y hy').2⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.closed_middle_height_and_displacement
