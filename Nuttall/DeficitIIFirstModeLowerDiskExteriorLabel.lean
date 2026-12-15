import Nuttall.DeficitIIFirstModeUpperDiskExteriorLabel
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI Nuttall.DeficitI.LensCommonCollar
open scoped ComplexConjugate
noncomputable section

/-- Only the outside-of-both-lips label matters here. It is invariant
under Schwarz reflection even on the negative real ray of the chart. -/
theorem c99_endpoint_angular_none_reflect
    (angle : ℝ → ℝ) (v : ℂ)
    (h : endpointTwoLipAngularRegion true angle v = none) :
    endpointTwoLipAngularRegion false angle (conj v) = none := by
  have ha (k : Bool) (x : ℂ) :
      endpointTwoLipAngularRegion k angle x = none ↔ |x.arg| ≤ angle (‖x‖^2) := by
    unfold endpointTwoLipAngularRegion
    by_cases h₁ : angle (‖x‖^2) < x.arg
    · simp [h₁,abs_le,not_le.mpr h₁]
    · by_cases h₂ : x.arg < -angle (‖x‖^2)
      · simp [h₁,h₂,abs_le,not_le.mpr h₂]
      · simp [h₁,h₂,abs_le,le_of_not_gt h₁,le_of_not_gt h₂]
  apply (ha false _).2
  have hArg : |(conj v).arg| = |v.arg| := by
    rw [Complex.arg_conj]
    by_cases hπ : v.arg = Real.pi <;> simp [hπ]
  rw [hArg,Complex.norm_conj]
  exact (ha true _).1 h

/-- Transport the exact upper exterior selector to the lower point
using the same stopped geometry and forward chart. -/
theorem c99_stopped_lower_label_none_from_upper
    (stop : D10ActualStoppedContour) (ρ : ℝ) (χ : ℝ → ℝ) (w : ℂ)
    (hTip : (stop.E false).chart.tip = conj (stop.E true).chart.tip)
    (hSeam : d8ActualStoppedLensSeam stop.E stop.Q false =
      -d8ActualStoppedLensSeam stop.E stop.Q true)
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false ≤ d8ActualStoppedLensSeam stop.E stop.Q true)
    (hF : stop.F false (conj w) = conj (stop.F true w))
    (hw : d8ActualStoppedLensSeam stop.E stop.Q true < w.im)
    (hUp : d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ w = none) :
    d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ (conj w) = none := by
  have hl : (conj w).im < d8ActualStoppedLensSeam stop.E stop.Q false := by
    rw [Complex.conj_im,hSeam]
    exact neg_lt_neg hw
  have hn : ¬ w.im < d8ActualStoppedLensSeam stop.E stop.Q false :=
    not_lt_of_ge (hOrder.trans hw.le)
  have heq : d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F false (conj w) ↔
      d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F true w := by
    unfold d8ActualStoppedEndpointChartRegion
    rw [hTip, ← map_sub, hF]
    simp only [Complex.norm_conj]
  by_cases hu : d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F true w
  · have hLower := heq.mpr hu
    simp only [d8ActualStoppedOuterLensLabel,if_neg hn,if_pos hw,if_pos hu] at hUp
    simp only [d8ActualStoppedOuterLensLabel,if_pos hl,if_pos hLower,hF]
    exact c99_endpoint_angular_none_reflect _ _ hUp
  · simp only [d8ActualStoppedOuterLensLabel,if_pos hl,if_neg (mt heq.mp hu)]

end
end Nuttall.DeficitII
