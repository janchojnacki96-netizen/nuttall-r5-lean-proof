import Nuttall.DeficitIActualEndpointAngularEqualityModelSupport
import Nuttall.DeficitIActualInverseLensRayRadiusStrictMono
import Nuttall.DeficitICauchyActualIndexedLipModelCarrier
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation
  LensHorizontalOverlap LensActualEndpointSupport
noncomputable section

/-- A true outer endpoint angular equality is on the literal clipped
native lip, for either tip and either physical bank. The representative
and stop remain those in the actual indexed lip receipt. -/
theorem actual_endpoint_angular_equality_mem_stopped_native_lip
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    {M : D8StoppedLipParent → CauchyAnalyticSource}
    {ρ stopL stopU : ℝ} {right : Bool}
    {gL c gU : ℝ → ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers M (E false).chart.Z (E true).chart.Z ρ Q.c₁ Q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (hStopL : ((E false).collar (endpointLensUpper false right)).stop = Q.C₁*ρ)
    (hStopU : ((E true).collar (endpointLensUpper true right)).stop = Q.C₁*ρ)
    (tip : Bool) {L F₁ F₂ : ℂ → ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip (F tip) F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hZ : D.Z = (E tip).chart.Z) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdhi : 0 < dhi)
    {w : ℂ} (hIn : d8ActualStoppedEndpointChartRegion E Q F tip w)
    (hDisk : ρ ≤ ‖w-(E tip).chart.tip‖)
    (hHeight : if tip then d8ActualStoppedLensSeam E Q true < w.im
      else w.im < d8ActualStoppedLensSeam E Q false)
    (hArg : (F tip w).arg = endpointSignedLipAngle tip right
      (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (‖F tip w‖^2)) :
    let side := endpointLensUpper tip right
    let start := ((E tip).collar side).start
    let stop := if tip then stopU else stopL
    0 ≤ start → start ≤ Q.C₁*ρ →
    ‖D.Z (lensRay side start)-(E tip).chart.tip‖ = ρ →
    2*(Q.C₁*ρ) ≤ stop → stop ≤ Q.S →
    (D.Z (lensHorizontal (Q.c₁*ρ) side stop)).im = d8ActualStoppedLensSeam E Q tip →
    w ∈ (d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
      ⋃ j, (M j).closedSource := by
  intro side start stop hStart0 hStart₁ hExit hStop₀ hStop₁ hStopY
  have hC₁ : 0 < Q.C₁ := by linarith only [Q.c₁_pos,hSmall]
  have hCρ : 0 ≤ Q.C₁*ρ := mul_nonneg hC₁.le hρ.1.le
  have hRadEnd : Q.C₁*ρ ≤ Q.S := by
    linarith only [hCρ,hStop₀,hStop₁]
  have hRad := actual_inverse_lensRay_radius_strictMono D side hdhi hCρ hRadEnd
  have hM : 0 ≤ Q.c₁*ρ := mul_nonneg Q.c₁_pos.le hρ.1.le
  have hMlt : Q.c₁*ρ < stop := by
    have he := mul_le_mul_of_nonneg_right hSmall hρ.1.le
    have hp : 0 < Q.c₁*ρ := mul_pos Q.c₁_pos hρ.1
    linarith only [he,hp,hStop₀]
  have hEnd : lensHorizontal (Q.c₁*ρ) side stop ∈ closedBall (0 : ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right, ← lensBeta_polar_eq_horizontal _ _ _ hM hMlt,
      lensPoint_norm _ _ _ (hM.trans hMlt.le)]
    exact hStop₁
  have hSide : sideSign tip * (D.Z (lensHorizontal (Q.c₁*ρ) side stop)).im ≤
      sideSign tip * w.im := by
    rw [hStopY]
    cases tip
    · simpa only [sideSign, Bool.false_eq_true, if_false, neg_one_mul, neg_le_neg_iff] using
        (show w.im ≤ d8ActualStoppedLensSeam E Q false from hHeight.le)
    · simpa only [sideSign, if_true, one_mul] using
        (show d8ActualStoppedLensSeam E Q true ≤ w.im from hHeight.le)
  have hw : w ∈ closedBall (E tip).chart.tip Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hIn.1.le
  have hm : F tip w ∈ closedBall (0 : ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact hIn.2.le
  have ha : (F tip w).arg = if side then lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (‖F tip w‖^2)
      else -lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (‖F tip w‖^2) := hArg
  have hmem := actual_endpoint_angular_equality_mem_physical_stopped_support C hρ.1
    hSmall side hw hm ha hDisk hStart0 hStart₁ hRad hExit hStop₀ hEnd hSide
  rw [hZ] at hmem
  have hU := N.physical_lip_union_eq_model_middle G E rfl rfl hStopL hStopU
  rw [hU]
  cases tip
  · exact Or.inl (Or.inl hmem)
  · exact Or.inl (Or.inr hmem)

/-- On a true admitted endpoint chart the negative model real axis
is precisely an excluded direction for points off the original cut.
Only the already used actual axis-to-cut input is required. -/
theorem actual_endpoint_chart_slit_of_off_curvedCut
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (tip : Bool) {b : ℝ} {χ : ℝ → ℝ} {F₁ F₂ Z₁ : ℂ → ℂ} {w : ℂ}
    (C : Chart Q (E tip).chart.tip (F tip) F₁ F₂ (E tip).chart.Z Z₁ (sideSign tip))
    (hAxis : ∀ t ∈ Icc 0 Q.S, (E tip).chart.Z (-(t:ℂ)) ∈ CurvedRoot.curvedCut b χ)
    (hIn : d8ActualStoppedEndpointChartRegion E Q F tip w)
    (hOff : w ∉ CurvedRoot.curvedCut b χ) :
    F tip w ∈ Complex.slitPlane := by
  by_contra h
  have hn := not_or.mp (fun h' => h (Complex.mem_slitPlane_iff.mpr h'))
  let t := -(F tip w).re
  have ht₀ : 0 ≤ t := neg_nonneg.mpr (le_of_not_gt hn.1)
  have ht₁ : t ≤ Q.S := by
    have he : t = |(F tip w).re| := (abs_of_nonpos (le_of_not_gt hn.1)).symm
    rw [he]
    exact (Complex.abs_re_le_norm _).trans hIn.2.le
  have hi : (F tip w).im = 0 := by
    by_contra hi
    exact hn.2 hi
  have hPt : -(t:ℂ) = F tip w := by
    apply Complex.ext
    · simp only [Complex.neg_re,Complex.ofReal_re,t,neg_neg]
    · simp only [Complex.neg_im,Complex.ofReal_im,neg_zero,hi]
  have hw : w ∈ closedBall (E tip).chart.tip Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hIn.1.le
  have hz : F tip w ∈ closedBall (0 : ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact hIn.2.le
  have hK := hAxis t ⟨ht₀,ht₁⟩
  rw [hPt,C.left w hw hz] at hK
  exact hOff hK

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_endpoint_angular_equality_mem_stopped_native_lip

#print axioms Nuttall.DeficitI.actual_endpoint_chart_slit_of_off_curvedCut
