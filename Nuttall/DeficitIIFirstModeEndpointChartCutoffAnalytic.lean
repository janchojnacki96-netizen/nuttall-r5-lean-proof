import Nuttall.DeficitIActualStoppedHEndpointChartCutoffRawNone
import Nuttall.DeficitIIFirstModeStoppedOuterNoneAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap
open Complex Set Filter MeasureTheory CurvedRoot PhysicalPhaseAdapter HomogeneousRow SzegoLocalTubeBound
open scoped Topology
noncomputable section

/-- At the artificial endpoint-chart cutoff, the literal stopped
first-mode row is analytic off the original source at nonreal height.
The buffer keeps the unopened branch, so no first-mode log-domain
assumption is needed at the chart boundary. -/
theorem firstMode_stopped_H_analyticAt_endpoint_chart_cutoff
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
    (hFront : stop.Q.R ≤ ‖w-(stop.E tip).chart.tip‖ ∨ stop.Q.S ≤ ‖stop.F tip w‖)
    (hAt : if tip then d8ActualStoppedLensSeam stop.E stop.Q true < w.im
      else w.im < d8ActualStoppedLensSeam stop.E stop.Q false)
    (hDisk : ∀ tip : Bool, (stop.E tip).ρ < ‖w-(stop.E tip).chart.tip‖)
    (hu : 0 < u) (hd : 0 < d)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hoff : w ∉ range (physicalMomentPoint a b χ)) (hIm : w.im ≠ 0) (j : Fin 2) :
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  have hTag := d8ActualStoppedOuterLensLabel_eventually_none_at_endpoint_chart_cutoff
    stop.E stop.Q stop.F F₁ F₂ Z₁ tip C hρ hSmall hPad hWidth hOrder χ hFront hAt
  have hD (t : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (stop.E t).ρ < ‖z-(stop.E t).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk t))
  have hRaw := firstModeLipRawRow_analyticAt_signed (h:=h) (R:=R) (lam:=lam) (ε:=ε)
    HS hd hu c ell none hI hoff hIm (Or.inl rfl) j
  apply hRaw.congr
  filter_upwards [hTag,hD false,hD true] with z hz h0 h1
  have hDz (t : Bool) : (stop.E t).ρ ≤ ‖z-(stop.E t).chart.tip‖ := by
    cases t
    · exact h0.le
    · exact h1.le
  rw [firstModeStoppedH_outer stop q p a b u h R lam d ε ρ χ c ell hDz,hz]

end
end Nuttall.DeficitII
