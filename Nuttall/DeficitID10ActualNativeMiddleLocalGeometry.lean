import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitICauchyActualMiddlePhysicalDisplacement
import Nuttall.DeficitIActualStoppedMiddleRailOrdinaryContinuity

namespace Nuttall.DeficitI

open Complex Set LensCommonCollar LensHorizontalOverlap LensGlobalBlend LensPhysicalOrientation
open LensEndpointActualLift RightStripBoundary

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 2800000 in
/-- The actual selector's two middle banks are ordinary-continuous and
strictly straddle the same old cut throughout the open middle window. -/
theorem D10ActualNativeGeometry.middle_local_continuity_and_strict_order
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool → ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : ρ ∈ Ioc 0 Q.ρmax) (hDepth : Q.V*Q.S ≤ p 1)
    (hχCont : ∀ y ∈ Ioo (-(p 1)) (p 1), ContinuousAt (LensEndpointActualLift.supportCut p X) y) :
    let E := J.contour.E
    let χ := LensEndpointActualLift.supportCut p X
    ∀ y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
      ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧ ContinuousAt χ y ∧
        g false y < χ y ∧ χ y < g true y := by
  intro E χ y hy g
  let Z := fun tip => (J.frame tip).D.Z
  let lL := d10NativeFixedStart Q Z false
  let rL := d10NativeFixedEnd Q Z false
  let lU := d10NativeFixedStart Q Z true
  let rU := d10NativeFixedEnd Q Z true
  let gL := d10NativeLowerGraph Q Z ρ χ
  let gU := d10NativeUpperGraph Q Z ρ χ
  let c := d10NativeCenterGraph ρ χ
  let G := fun bank => d8LipMiddleAbscissa rL (-rU) (gL bank) (c bank) (gU bank)
  have hA : (E true).chart.tip.im = p 1 := congrArg Complex.im (J.frame true).center
  have hB : (E false).chart.tip.im = -(p 1) := congrArg Complex.im (J.frame false).center
  have hZ (tip : Bool) : (E tip).chart.Z = Z tip := (J.frame tip).Z_eq
  have hLo : d8ActualStoppedLensSeam E Q false = lL := by
    change ((E false).chart.Z (-(Q.t₀:ℂ))).im+d8AxisFixedWidth Q = lL
    rw [hZ false]
    rfl
  have hUp : d8ActualStoppedLensSeam E Q true = -lU := by
    simp only [d8ActualStoppedLensSeam,hZ,if_true]
    change _ = -(((d8ConjugateChartFn (Z true)) (-(Q.t₀:ℂ))).im+d8AxisFixedWidth Q)
    ring
  have hg (bank : Bool) : g bank = G bank := by
    dsimp only [g,d8ActualStoppedLensMiddleAbscissa]
    rw [hZ false,hZ true]
    rfl
  have hy' : y∈Icc lL (-lU) :=
    ⟨by simpa only [hLo] using hy.1.le,by simpa only [hUp] using hy.2.le⟩
  have hData (bank : Bool) : D8LipMiddleData (gL bank) (c bank) (gU bank) lL rL (-rU) (-lU) :=
    d8ActualFixedWindow_middleData (ρ:=ρ) (J.frame true).C (J.frame false).C hA hB hDepth χ bank
  have hBand := (d8ActualFixedWindow_axis_anchors_and_middle_band
    (J.frame true).C (J.frame false).C hA hB).2.2 hy'
  have hDepthPos : 0 < Q.my*Q.t₀ := mul_pos Q.my_pos Q.t₀_pos
  have hχy : ContinuousAt χ y :=
    hχCont y ⟨by linarith only [hBand.1,hDepthPos],by linarith only [hBand.2,hDepthPos]⟩
  have hChartL : Chart Q (E false).chart.tip
      (d10FrameMap p false (E false).chart.tip)
      (d10FrameDeriv p false (E false).chart.tip) (d10FrameSecond p false (E false).chart.tip)
      (E false).chart.Z (J.frame false).D.Z₁ (-1) := by
    rw [hZ false]
    exact (J.frame false).C
  have hChartU : Chart Q (E true).chart.tip
      (d10FrameMap p true (E true).chart.tip)
      (d10FrameDeriv p true (E true).chart.tip) (d10FrameSecond p true (E true).chart.tip)
      (E true).chart.Z (J.frame true).D.Z₁ 1 := by
    rw [hZ true]
    exact (J.frame true).C
  have hAL : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ (((E false).chart.Z (-(t:ℂ))).im)=(E false).chart.Z (-(t:ℂ)) := by
    simpa only [hZ false] using (J.frame false).axisGraph
  have hAU : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ (((E true).chart.Z (-(t:ℂ))).im)=(E true).chart.Z (-(t:ℂ)) := by
    simpa only [hZ true] using (J.frame true).axisGraph
  have hCont (bank : Bool) : ContinuousAt (g bank) y := by
    apply actual_stopped_middle_rail_continuousAt E Q hChartL hChartU hρ bank hAL hAU
      ⟨hy.1.le,hy.2.le⟩ hχy
    simp only [hZ false,hZ true]
    exact (hData bank).middle_order
  have hSigned (bank : Bool) : 0 < sideSign bank*(G bank y-χ y) := by
    have hM : 0 < Q.M := by unfold Scales.M; positivity [Q.U_pos,Q.μ_pos]
    have hPos : 0 < min (Q.c₁/Q.M) 1 * ρ :=
      mul_pos (lt_min (div_pos Q.c₁_pos hM) zero_lt_one) hρ.1
    have h := d8ActualFixedWindow_splice_signed_displacements (J.frame true).C (J.frame false).C
      (J.frame false).axisGraph (J.frame true).axisGraph hρ bank
    by_cases hL : y ≤ rL
    · have hY : y∈Icc lL rL := ⟨hy'.1,hL⟩
      rw [show G bank y=gL bank y from (hData bank).restrictions.1 hY]
      exact hPos.trans_le ((h.1 y hY).1)
    · by_cases hU : -rU ≤ y
      · have hY : y∈Icc (-rU) (-lU) := ⟨hU,hy'.2⟩
        rw [show G bank y=gU bank y from (hData bank).restrictions.2.2 hY]
        exact hPos.trans_le ((h.2 y hY).1)
      · have hY : y∈Icc rL (-rU) := ⟨(not_le.mp hL).le,(not_le.mp hU).le⟩
        rw [show G bank y=c bank y from (hData bank).restrictions.2.1 hY]
        have hc : sideSign bank*(c bank y-χ y)=ρ := by
          cases bank <;> simp [c,d10NativeCenterGraph,sideSign] <;> ring
        rw [hc]
        exact hρ.1
  exact ⟨hCont false,hCont true,hχy,
    by rw [hg false]; have h := hSigned false; simp [sideSign] at h; linarith only [h],
    by rw [hg true]; have h := hSigned true; simp [sideSign] at h; linarith only [h]⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.middle_local_continuity_and_strict_order
