import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitICauchyActualStoppedHUpperCapAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensHorizontalOverlap LensCommonCollar
open Complex Set Filter MeasureTheory CurvedRoot PhysicalPhaseAdapter HomogeneousRow SzegoLocalTubeBound
open scoped Topology Matrix BigOperators ComplexConjugate
noncomputable section

/-- Literal lower-disk stopped row: derive the analytic signed source
row with its own weight and use the exact first-mode Airy inverse. -/
theorem firstMode_stopped_H_lower_entry_analyticAt_of_reflected_firstMode_P
    (stop : D10ActualStoppedContour)
    {n p : ℕ} {a b u h R lam d ε ρ Xr L η B G : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ} {w : ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hd : 0 < d) (hu : 0 < u) (c : Fin p → ℂ) (ell : ℂ)
    (hI : Integrable (firstModeSourceDensity n p a b d ε χ c))
    (hoff : w ∉ range (physicalMomentPoint a b χ)) (hIm : w.im ≠ 0)
    (hChart : ContinuousAt (stop.F false) w)
    (hSlit : stop.F false w ∈ Complex.slitPlane)
    (hPos : (stop.F false w).arg ≠ 2*Real.pi/3)
    (hNeg : (stop.F false w).arg ≠ -(2*Real.pi/3))
    (hIn : ‖w-(stop.E false).chart.tip‖ < (stop.E false).ρ)
    (hOther : (stop.E true).ρ < ‖w-(stop.E true).chart.tip‖)
    (hDomain : endpointCircleLensRegion false (stop.F false w) = none ∨
      w ∈ firstModeLogDomain d) (j : Fin 2) :
    let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (n:ℝ) ρ a b d χ (stop.F true) φ
    (∀ i j : Fin 2, AnalyticAt ℂ (fun z => PU z i j) (conj w)) →
    IsUnit (PU (conj w)) →
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop n p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro φ PU hPU hU
  let P := OuterReflection.lowerParametrixReflection PU
  let S := firstModeLensRow (endpointCircleLensRegion false (stop.F false w))
      n p a b u h R lam d ε χ c ell
  have hS (i : Fin 2) : AnalyticAt ℂ (fun z => S z i) w :=
    firstMode_fixed_lensRow_analyticAt (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      HS hd hu c ell _ hI hoff hIm hDomain i
  have hP (i k : Fin 2) : AnalyticAt ℂ (fun z => P z i k) w := by
    obtain ⟨r,hr,hb⟩ := (hPU i k).exists_ball_analyticOnNhd
    have hX := analyticOnNhd_conj_reflected (V:=Metric.ball (conj w) r) Metric.isOpen_ball hb
    exact hX w (Metric.mem_ball_self hr)
  have hUD : (PU (conj w)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hU).ne_zero
  have hD : (P w).det ≠ 0 := by
    intro hz
    have he : (P w).det = conj ((PU (conj w)).det) := by
      simp only [P,OuterReflection.lowerParametrixReflection,Matrix.det_fin_two,Matrix.map_apply,map_sub,map_mul]
    rw [he] at hz
    exact hUD (by simpa only [Complex.conj_conj,map_zero] using congrArg (conj : ℂ→ℂ) hz)
  have hPinv := d8AnalyticMatInverse_entry hP hD
  have hRow : AnalyticAt ℂ (fun z => (S z ᵥ* (P z)⁻¹) j) w := by
    simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    exact ((hS 0).mul (hPinv 0 j)).add ((hS 1).mul (hPinv 1 j))
  have hArg := (Complex.continuousAt_arg hSlit).comp hChart
  have hReg := endpointCircleLensRegion_eventually_const false hArg hPos hNeg
  have hDiskN : ∀ᶠ z in 𝓝 w, ‖z-(stop.E false).chart.tip‖ < (stop.E false).ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hIn)
  have hOtherN : ∀ᶠ z in 𝓝 w, (stop.E true).ρ < ‖z-(stop.E true).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds hOther)
  apply hRow.congr
  filter_upwards [hReg,hDiskN,hOtherN] with z hzR hzIn hzOut
  simp only [firstModeStoppedH,hzIn,if_true,Bool.false_eq_true,if_false,WithLp.ofLp_toLp,hzR,S,P,PU,φ]

end
end Nuttall.DeficitII
