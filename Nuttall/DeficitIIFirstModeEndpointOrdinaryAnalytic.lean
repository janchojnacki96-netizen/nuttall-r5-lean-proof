import Nuttall.DeficitIActualStoppedHEndpointOrdinaryRawBank
import Nuttall.DeficitIIFirstModeStoppedOuterNoneAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap
open Complex Set Filter MeasureTheory CurvedRoot PhysicalPhaseAdapter HomogeneousRow SzegoLocalTubeBound
open scoped Topology
noncomputable section

/-- For admitted strict exterior endpoint points away from genuine angular faces, the actual stopped first-mode component is analytic on its fixed signed branch. -/
theorem firstMode_stopped_H_analyticAt_endpoint_ordinary
    (stop : D10ActualStoppedContour)
    (tip : Bool)
    {q p : ℕ} {a b u h R lam d ε ρ Xr L η B Gcap : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false ≤
      d8ActualStoppedLensSeam stop.E stop.Q true)
    (hAt : if tip then d8ActualStoppedLensSeam stop.E stop.Q true < w.im
      else w.im < d8ActualStoppedLensSeam stop.E stop.Q false)
    (hIn : d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F tip w)
    (hF : ContinuousAt (stop.F tip) w) (hSlit : stop.F tip w ∈ Complex.slitPlane)
    (hPlus : (stop.F tip w).arg ≠ lensTurnAngleAtSq ρ stop.Q.c₁ stop.Q.C₁ (‖stop.F tip w‖^2))
    (hMinus : (stop.F tip w).arg ≠ -lensTurnAngleAtSq ρ stop.Q.c₁ stop.Q.C₁ (‖stop.F tip w‖^2))
    (hDisk : ∀ tip : Bool, (stop.E tip).ρ < ‖w-(stop.E tip).chart.tip‖)
    (hu : 0 < u) (hd : 0 < d)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hoff : w ∉ range (physicalMomentPoint a b χ)) (hIm : w.im ≠ 0)
    (hDom : endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ stop.Q.c₁ stop.Q.C₁)
      (stop.F tip w) = none ∨ w ∈ firstModeLogDomain d) (j : Fin 2) :
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  let tag := endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ stop.Q.c₁ stop.Q.C₁) (stop.F tip w)
  have hTag := d8ActualStoppedOuterLensLabel_eventually_fixed_endpoint
    stop.E stop.Q stop.F tip ρ χ hOrder hAt hIn hF hSlit hPlus hMinus
  have hD (t : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (stop.E t).ρ < ‖z-(stop.E t).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk t))
  have hRaw := firstModeLipRawRow_analyticAt_signed (h:=h) (R:=R) (lam:=lam) (ε:=ε)
    HS hd hu c ell tag hI hoff hIm hDom j
  apply hRaw.congr
  filter_upwards [hTag,hD false,hD true] with z hz h0 h1
  have hDz (t : Bool) : (stop.E t).ρ ≤ ‖z-(stop.E t).chart.tip‖ := by
    cases t
    · exact h0.le
    · exact h1.le
  rw [firstModeStoppedH_outer stop q p a b u h R lam d ε ρ χ c ell hDz,hz]

end
end Nuttall.DeficitII
