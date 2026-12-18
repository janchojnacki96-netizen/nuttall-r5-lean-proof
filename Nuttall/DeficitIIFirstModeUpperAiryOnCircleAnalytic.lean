import Nuttall.DeficitIIFirstModeFixedSectorAnalytic
import Nuttall.DeficitILensActualCircleExitWedge
import Mathlib.Topology.Instances.Matrix

namespace Nuttall.DeficitII
open Nuttall.DeficitI Airy Airy.Saddle CurvedRoot LensCommonCollar SzegoLocalTubeBound TruncatedDeformation LowerEndpointGraph LensPhysicalOrientation
open Complex Set Filter Metric
open scoped Matrix Topology
noncomputable section

set_option maxHeartbeats 2400000 in
/-- The selected first-mode Airy matrix has an ordinary germ on the
literal radius ρ, not only strictly inside the disk. Use the actual
circle exit comparison while retaining the first-mode prefactor. -/
theorem firstMode_upperCircleValue_analyticAt_regular_circle
    {q ρ a b d Xr L η B G dlo dhi : ℝ} {χ : ℝ → ℝ}
    {U V V₀ : Set ℂ} {Lc chart C₁ C₂ φ : ℂ → ℂ} {w : ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) chart C₁ C₂ D.Z D.Z₁ 1)
    (hq : 0 < q) (hd : 0 < d) (hdhi : 0 < dhi)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V V₀)
    (hIm : (chart w).im ≠ 0)
    (hPos : (chart w).arg ≠ 2*Real.pi/3) (hNeg : (chart w).arg ≠ -(2*Real.pi/3))
    (hoff : w ∉ curvedCut b χ) (hDom : w ∈ firstModeLogDomain d)
    (hρ : 0 < ρ) (hCircle : ‖w-cartPoint a b‖ = ρ)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S) (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hAxis : ∀ t∈Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hRayOff : ∀ t∈Ioo 0 (2*ρ), cartPoint a b+t•I ∉ curvedCut b χ)
    (hNew : w ≠ cartPoint a b+ρ•I)
    (hDomN : ∀ᶠ z : ℂ in 𝓝 w, z ∈ firstModeLogDomain d)
    (hPhase : AnalyticAt ℂ φ w) :
    (∀ i j : Fin 2, AnalyticAt ℂ
      (fun z => firstModeUpperCircleValue q ρ a b d χ chart φ z i j) w) ∧
    IsUnit (firstModeUpperCircleValue q ρ a b d χ chart φ w) := by
  classical
  let A := cartPoint a b
  let ζ := fun z : ℂ => ((q^(2/3:ℝ):ℝ):ℂ)*chart z
  let sector := d7CircleTableSector (chart w).arg
  let base := fun z : ℂ => d7PhysicalParametrix (firstModeOuterUnit a b d χ z)
    (firstModeHalfWeightUnit d z) sector (ζ z) (ζ z).arg
  let W := physicalSameRadiusExitWedge chart A I 1 (2*ρ)
  let c := fun z : ℂ => d7ExitCoefficient (firstModePrefactor d z) (φ z) q
  let P0 := fun z : ℂ => d7ShiftExit (decide (W w)) (base z) (c z)
  have hDiff : DifferentiableOn ℂ chart (ball A Q.R) := fun z hz =>
    (C.forward z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
  have hw : w∈ball A Q.R := by
    rw [mem_ball,dist_eq_norm,show ‖w-A‖=ρ from hCircle]
    linarith only [hρ,hρR]
  have hChart : AnalyticAt ℂ chart w := hDiff.analyticOnNhd isOpen_ball w hw
  have hSlit : chart w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hIm)
  have hζIm : (ζ w).im ≠ 0 := by
    simpa only [ζ,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using
      mul_ne_zero (Real.rpow_pos_of_pos hq (2/3:ℝ)).ne' hIm
  have hζSlit : ζ w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hζIm)
  have hArg := (Complex.continuousAt_arg hSlit).comp hChart.continuousAt
  have hθ₀ : (chart w).arg ≠ 0 := fun hz => hIm ((Complex.arg_eq_zero_iff.mp hz).2)
  have hSec := d7CircleTableSector_eventually_const hArg hNeg hθ₀ hPos
  have hW : ∀ᶠ z in 𝓝 w, W z ↔ W w :=
    actual_circle_true_exit_wedge_eventually_const D C hdhi hρ hρR hρS hSmall
      Complex.norm_I hCircle hAxis hRayOff hoff hθ₀ hNew
  have he : P0 =ᶠ[𝓝 w] firstModeUpperCircleValue q ρ a b d χ chart φ := by
    filter_upwards [hSec,hW] with z hs hzW
    have hArgZ : (ζ z).arg = (chart z).arg :=
      Complex.arg_real_mul _ (Real.rpow_pos_of_pos hq _)
    change P0 z = d7ShiftExit (decide (W z))
      (d7PhysicalParametrix (firstModeOuterUnit a b d χ z) (firstModeHalfWeightUnit d z)
        (d7CircleTableSector (chart z).arg) (ζ z) (chart z).arg) (c z)
    change d7CircleTableSector (chart z).arg = sector at hs
    change W z ↔ W w at hzW
    simp only [P0,hzW,base,hArgZ,hs]
  have hBase : (∀ i j : Fin 2, AnalyticAt ℂ (fun z => base z i j) w) ∧ IsUnit (base w) :=
    firstMode_fixed_sector_parametrix_analyticAt sector hChart HS hoff hd hDom hζSlit
  have hPref : AnalyticAt ℂ (firstModePrefactor d) w := by
    apply ((firstModeLog_analyticOnNhd hd w hDom).cexp).congr
    exact hDomN.mono fun z hz => exp_firstModeLog hz
  have hc : AnalyticAt ℂ c w := by
    change AnalyticAt ℂ (fun z => firstModePrefactor d z*Complex.exp ((q:ℂ)*φ z)) w
    exact hPref.mul ((analyticAt_const.mul hPhase).cexp)
  have hS (i j : Fin 2) : AnalyticAt ℂ (fun z => d7ExitShear (c z) i j) w := by
    fin_cases i <;> fin_cases j
    · exact analyticAt_const
    · exact hc
    · exact analyticAt_const
    · exact analyticAt_const
  have hUS : IsUnit (d7ExitShear (c w)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [d7ExitShear_det]; exact isUnit_one)
  constructor
  · intro i j
    suffices hP0 : AnalyticAt ℂ (fun z => P0 z i j) w from
      hP0.congr (he.mono fun _ hz => congrArg (fun M : Mat => M i j) hz)
    by_cases hIn : W w
    · have hDec : decide (W w) = true := by simp [hIn]
      simp only [P0,hDec,d7ShiftExit,if_true,Matrix.mul_apply,Fin.sum_univ_two]
      exact ((hBase.1 i 0).mul (hS 0 j)).add ((hBase.1 i 1).mul (hS 1 j))
    · have hDec : decide (W w) = false := by simp [hIn]
      simpa only [P0,hDec,d7ShiftExit,Bool.false_eq_true,if_false] using hBase.1 i j
  · rw [← he.self_of_nhds]
    by_cases hIn : W w
    · have hDec : decide (W w) = true := by simp [hIn]
      simpa only [P0,hDec,d7ShiftExit,if_true] using hBase.2.mul hUS
    · have hDec : decide (W w) = false := by simp [hIn]
      simpa only [P0,hDec,d7ShiftExit,Bool.false_eq_true,if_false] using hBase.2

end
end Nuttall.DeficitII
