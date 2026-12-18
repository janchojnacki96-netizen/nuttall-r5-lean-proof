import Nuttall.DeficitID10ActualClosedMiddleDisplacement
import Nuttall.DeficitID10ActualNativeGeometryContour

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensHorizontalOverlap
open LensEndpointActualLift RightStripBoundary LensPhysicalOrientation
noncomputable section
set_option autoImplicit false

/-- Vertical depth of the literal closed middle window provides both
strict physical disk exclusions, with no premise on the real part.
The proved radius comparison uses the same fixed chart as the stop. -/
theorem firstMode_actual_middle_height_and_disk_clearance
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hRad : ∀ tip, (J.contour.E tip).ρ < Q.my*Q.t₀) :
    let E := J.contour.E
    ∀ z : ℂ, z.im∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) →
      z.im∈Ioo (-(p 1)) (p 1) ∧ ∀ tip, (E tip).ρ < ‖z-(E tip).chart.tip‖ := by
  intro E z hz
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
  have hL : d8ActualStoppedLensSeam E Q false = d10NativeFixedStart Q Z false := rfl
  have hU : d8ActualStoppedLensSeam E Q true = -d10NativeFixedStart Q Z true := by
    simp only [d8ActualStoppedLensSeam, d10NativeFixedStart, d10NativeFixedEdge,
      if_true, Z, neg_add, sub_eq_add_neg]
  have hz' : z.im ∈ Icc (d10NativeFixedStart Q Z false) (-d10NativeFixedStart Q Z true) := by
    simpa only [hL,hU] using hz
  have hy := (d8ActualFixedWindow_axis_anchors_and_middle_band (C true) (C false) hA hB).2.2 hz'
  change z.im ∈ Icc (-(p 1)+Q.my*Q.t₀) (p 1-Q.my*Q.t₀) at hy
  have hDepth : 0 < Q.my*Q.t₀ := mul_pos Q.my_pos Q.t₀_pos
  refine ⟨⟨by linarith only [hy.1,hDepth],by linarith only [hy.2,hDepth]⟩,?_⟩
  intro tip
  cases tip
  · have hh := Complex.im_le_norm (z-(E false).chart.tip)
    rw [Complex.sub_im,hB] at hh
    exact (hRad false).trans_le (by linarith only [hy.1,hh])
  · have hh := Complex.im_le_norm ((E true).chart.tip-z)
    rw [Complex.sub_im,hA,norm_sub_rev] at hh
    exact (hRad true).trans_le (by linarith only [hy.2,hh])

end
end Nuttall.DeficitII
