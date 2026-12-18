import Nuttall.DeficitIActualStoppedOuterActiveLabelCutTube
import Nuttall.DeficitIIFirstModePhysicalSeamAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Metric CurvedRoot LensCommonCollar LensPhysicalOrientation
  LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound
noncomputable section

/-- For the literal first-mode weight only the active outer branch must
lie in its logarithm domain; that follows from the same signed chart tube. -/
theorem firstMode_stopped_outer_activeLabel_mem_logDomain
    (stop : D10ActualStoppedContour) (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    {a b d ρ M Xr L η B Gcap : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (C : ∀ tip : Bool, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (stop.E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hρ : 0 < ρ) (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hM : max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m)) < M)
    (hAxis : ∀ (tip : Bool) t, t ∈ Icc 0 stop.Q.S →
      (stop.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hMid : ∀ y ∈ Icc (d8ActualStoppedLensSeam stop.E stop.Q false)
        (d8ActualStoppedLensSeam stop.E stop.Q true), y ∈ Icc (-b) b ∧
      ∀ bank : Bool, |d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ bank y-χ y| ≤
        (max (stop.Q.c₁/stop.Q.m) 1)*ρ)
    {w : ℂ} (hAct : d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ w ≠ none) :
    w ∈ firstModeLogDomain d := by
  apply HS.tube_subset
  change infDist w (curvedCut b χ) < M*ρ
  exact (actual_stopped_outer_activeLabel_infDist_le stop.E stop.Q stop.F F₁ F₂ Z₁
    C hρ hSmall hAxis hMid w hAct).trans_lt (mul_lt_mul_of_pos_right hM hρ)

/-- At either seam and throughout the middle, the outer label is
exactly its graph label, including at the two boundary heights. -/
theorem firstMode_stopped_outer_closedMiddle_active
    (stop : D10ActualStoppedContour) {ρ : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hw : w.im ∈ Icc (d8ActualStoppedLensSeam stop.E stop.Q false)
      (d8ActualStoppedLensSeam stop.E stop.Q true))
    (hAct : let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
      openedGraphLipRegion (g false) (g true) χ w ≠ none) :
    d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ w ≠ none := by
  rw [d8ActualStoppedOuterLensLabel_middle stop.E stop.Q stop.F ρ χ hw]
  exact hAct

/-- Strict endpoint selectors reduce to their admitted angular label
without assigning a branch outside the endpoint chart. -/
theorem firstMode_stopped_outer_strictEndpoint_active
    (stop : D10ActualStoppedContour) (tip : Bool) {ρ : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false ≤
      d8ActualStoppedLensSeam stop.E stop.Q true)
    (hAt : if tip then d8ActualStoppedLensSeam stop.E stop.Q true < w.im
      else w.im < d8ActualStoppedLensSeam stop.E stop.Q false)
    (hChart : d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F tip w)
    (hAct : endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ stop.Q.c₁ stop.Q.C₁)
      (stop.F tip w) ≠ none) :
    d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ w ≠ none := by
  cases tip
  · have hL : w.im < d8ActualStoppedLensSeam stop.E stop.Q false := hAt
    simpa only [d8ActualStoppedOuterLensLabel,if_pos hL,if_pos hChart] using hAct
  · have hU : d8ActualStoppedLensSeam stop.E stop.Q true < w.im := hAt
    have hL : ¬ w.im < d8ActualStoppedLensSeam stop.E stop.Q false :=
      not_lt_of_ge (hOrder.trans hU.le)
    simpa only [d8ActualStoppedOuterLensLabel,if_neg hL,if_pos hU,if_pos hChart] using hAct

end
end Nuttall.DeficitII
