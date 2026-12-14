import Nuttall.DeficitIActualEndpointAngularEqualityNativeLip
import Nuttall.DeficitIIFirstModeEndpointChartCutoffAnalytic
import Nuttall.DeficitIIFirstModeEndpointOrdinaryAnalytic
import Nuttall.DeficitIActualStoppedHExteriorStrictEndpointAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap
open Complex Set Filter MeasureTheory Metric CurvedRoot PhysicalPhaseAdapter HomogeneousRow SzegoLocalTubeBound
open scoped Topology
noncomputable section

/-- Dispatch the literal strict endpoint exterior using the actual inverse chart and exclusion of native contacts. -/
theorem firstMode_stopped_H_analyticAt_strict_endpoint
    (stop : D10ActualStoppedContour)
    (F₁ F₂ Z₁ : Bool → ℂ → ℂ) (tip : Bool)
    {q p : ℕ} {a b u h R lam d ε ρ Xr L η B Gcap : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (C : Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (stop.E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hρ : ρ ∈ Ioc 0 stop.Q.ρmax) (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hPad : stop.Q.V*(stop.Q.c₁*ρ) ≤ d8AxisFixedWidth stop.Q)
    (hWidth : stop.Q.c₁*ρ ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false ≤
      d8ActualStoppedLensSeam stop.E stop.Q true)
    (hAt : if tip then d8ActualStoppedLensSeam stop.E stop.Q true < w.im
      else w.im < d8ActualStoppedLensSeam stop.E stop.Q false)
    (hDisk : ∀ tip : Bool, (stop.E tip).ρ < ‖w-(stop.E tip).chart.tip‖)
    (hu : 0 < u) (hd : 0 < d)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hoff : w ∉ range (physicalMomentPoint a b χ)) (hIm : w.im ≠ 0)
    (hAxis : ∀ t∈Icc 0 stop.Q.S, (stop.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hContact : ∀ right : Bool, d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F tip w →
      (stop.F tip w).arg = endpointSignedLipAngle tip right
        (lensTurnAngleAtSq ρ stop.Q.c₁ stop.Q.C₁) (‖stop.F tip w‖^2) → False)
    (hDomain : d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F tip w →
      endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ stop.Q.c₁ stop.Q.C₁)
        (stop.F tip w) = none ∨ w ∈ firstModeLogDomain d) (j : Fin 2) :
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  by_cases hw : d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F tip w
  · have hK : w ∉ curvedCut b χ := by
      intro hk
      apply hoff
      rw [physicalMomentPoint_range_eq (And.intro HS.graph.left_end HS.graph.right_end)]
      exact Or.inl hk
    have hSlit := actual_endpoint_chart_slit_of_off_curvedCut stop.E stop.Q stop.F tip C hAxis hw hK
    let Θ := lensTurnAngleAtSq ρ stop.Q.c₁ stop.Q.C₁ (‖stop.F tip w‖^2)
    have hp : (stop.F tip w).arg ≠ Θ := by
      intro he
      apply hContact (!tip) hw
      cases tip <;> simpa [endpointSignedLipAngle,endpointLensUpper,Bool.xor,Θ] using he
    have hm : (stop.F tip w).arg ≠ -Θ := by
      intro he
      apply hContact tip hw
      cases tip <;> simpa [endpointSignedLipAngle,endpointLensUpper,Bool.xor,Θ] using he
    have hCF := (C.forward w (by
      rw [mem_closedBall,dist_eq_norm]
      exact hw.1.le)).1.continuousAt
    exact firstMode_stopped_H_analyticAt_endpoint_ordinary stop tip hOrder hAt hw hCF hSlit hp hm
      hDisk hu hd HS c ell hI hoff hIm (hDomain hw) j
  · have hf : stop.Q.R ≤ ‖w-(stop.E tip).chart.tip‖ ∨ stop.Q.S ≤ ‖stop.F tip w‖ := by
      by_cases hR₁ : ‖w-(stop.E tip).chart.tip‖ < stop.Q.R
      · exact Or.inr (le_of_not_gt (fun hS => hw ⟨hR₁,hS⟩))
      · exact Or.inl (le_of_not_gt hR₁)
    exact firstMode_stopped_H_analyticAt_endpoint_chart_cutoff stop F₁ F₂ Z₁ tip C hρ hSmall
      hPad hWidth hOrder hf hAt hDisk hu hd HS c ell hI hoff hIm j

end
end Nuttall.DeficitII
