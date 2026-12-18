import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitICauchyActualStoppedHUpperCapAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensHorizontalOverlap LensCommonCollar
open Complex Set Filter MeasureTheory CurvedRoot PhysicalPhaseAdapter HomogeneousRow SzegoLocalTubeBound
open scoped Topology Matrix BigOperators
noncomputable section

/-- Literal upper-disk stopped row: derive the analytic signed source
row with its own weight and use the exact first-mode Airy inverse. -/
theorem firstMode_stopped_H_upper_entry_analyticAt_of_firstMode_P
    (stop : D10ActualStoppedContour)
    {n p : ℕ} {a b u h R lam d ε ρ Xr L η B G : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ} {w : ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hd : 0 < d) (hu : 0 < u) (c : Fin p → ℂ) (ell : ℂ)
    (hI : Integrable (firstModeSourceDensity n p a b d ε χ c))
    (hoff : w ∉ range (physicalMomentPoint a b χ)) (hIm : w.im ≠ 0)
    (hChart : ContinuousAt (stop.F true) w)
    (hSlit : stop.F true w ∈ Complex.slitPlane)
    (hPos : (stop.F true w).arg ≠ 2*Real.pi/3)
    (hNeg : (stop.F true w).arg ≠ -(2*Real.pi/3))
    (hIn : ‖w-(stop.E true).chart.tip‖ < (stop.E true).ρ)
    (hOther : (stop.E false).ρ < ‖w-(stop.E false).chart.tip‖)
    (hDomain : endpointCircleLensRegion true (stop.F true w) = none ∨
      w ∈ firstModeLogDomain d) (j : Fin 2) :
    let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (n:ℝ) ρ a b d χ (stop.F true) φ
    (∀ i j : Fin 2, AnalyticAt ℂ (fun z => PU z i j) w) →
    IsUnit (PU w) →
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop n p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro φ P hP hUnit
  let S := firstModeLensRow (endpointCircleLensRegion true (stop.F true w))
      n p a b u h R lam d ε χ c ell
  have hS (i : Fin 2) : AnalyticAt ℂ (fun z => S z i) w :=
    firstMode_fixed_lensRow_analyticAt (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      HS hd hu c ell _ hI hoff hIm hDomain i
  have hD : (P w).det≠0 := ((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero
  have hPinv := d8AnalyticMatInverse_entry hP hD
  have hRow : AnalyticAt ℂ (fun z => (S z ᵥ* (P z)⁻¹) j) w := by
    simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    exact ((hS 0).mul (hPinv 0 j)).add ((hS 1).mul (hPinv 1 j))
  have hArg := (Complex.continuousAt_arg hSlit).comp hChart
  have hReg := endpointCircleLensRegion_eventually_const true hArg hPos hNeg
  have hDiskN : ∀ᶠ z in 𝓝 w, ‖z-(stop.E true).chart.tip‖ < (stop.E true).ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hIn)
  have hOtherN : ∀ᶠ z in 𝓝 w, (stop.E false).ρ < ‖z-(stop.E false).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds hOther)
  apply hRow.congr
  filter_upwards [hReg,hDiskN,hOtherN] with z hzR hzIn hzOut
  have hn : ¬ ‖z-(stop.E false).chart.tip‖ < (stop.E false).ρ := not_lt_of_ge hzOut.le
  simp only [firstModeStoppedH,hn,if_false,hzIn,if_true,WithLp.ofLp_toLp,hzR,S,P,φ]

end
end Nuttall.DeficitII
