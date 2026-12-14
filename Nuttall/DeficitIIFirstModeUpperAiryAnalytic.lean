import Nuttall.DeficitIIFirstModeFixedSectorAnalytic
import Nuttall.DeficitIActualUpperExitWedgeLocallyConstant

namespace Nuttall.DeficitII
open Nuttall.DeficitI Airy Airy.Saddle CurvedRoot LensCommonCollar SzegoLocalTubeBound TruncatedDeformation LowerEndpointGraph LensPhysicalOrientation
open Complex Set Filter Metric
open scoped Matrix Topology
noncomputable section

/-- Literal signed upper Airy matrix on a regular chart, including the
actual exit shear. The same-radius wedge stabilizes by the native
chart lemma; the scalar is the first-mode prefactor, not the full weight. -/
theorem firstMode_upperCircleValue_analyticAt_regular
    {q ρ a b d Xr L η B G dlo dhi : ℝ} {χ : ℝ → ℝ}
    {U V V₀ : Set ℂ} {Lc chart C₁ C₂ φ : ℂ → ℂ} {w : ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) chart C₁ C₂ D.Z D.Z₁ 1)
    (hq : 0 < q) (hd : 0 < d) (hdhi : 0 < dhi)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V V₀)
    (hw : w∈ball (cartPoint a b) Q.R) (hModel : chart w∈ball (0:ℂ) Q.S)
    (hIm : (chart w).im ≠ 0)
    (hPos : (chart w).arg ≠ 2*Real.pi/3) (hNeg : (chart w).arg ≠ -(2*Real.pi/3))
    (hoff : w ∉ curvedCut b χ) (hDom : w ∈ firstModeLogDomain d)
    (hInner : 0 < ‖w-cartPoint a b‖) (hDisk : ‖w-cartPoint a b‖ < ρ)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S) (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hRayOff : ∀ t∈Ioo 0 (2*ρ), w≠cartPoint a b+t•I)
    (hTrueNeg : ∀ t∈Ioo 0 (2*ρ), (chart (cartPoint a b+t•I)).arg < 0)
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
  have hChart : AnalyticAt ℂ chart w := hDiff.analyticOnNhd isOpen_ball w hw
  have hSlit : chart w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hIm)
  have hζIm : (ζ w).im ≠ 0 := by
    simpa only [ζ,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using
      mul_ne_zero (Real.rpow_pos_of_pos hq (2/3:ℝ)).ne' hIm
  have hζSlit : ζ w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hζIm)
  have hArg := (Complex.continuousAt_arg hSlit).comp hChart.continuousAt
  have hθ₀ : (chart w).arg ≠ 0 := fun hz => hIm ((Complex.arg_eq_zero_iff.mp hz).2)
  have hSec := d7CircleTableSector_eventually_const hArg hNeg hθ₀ hPos
  have hW : ∀ᶠ z in 𝓝 w, W z ↔ W w := by
    rcases lt_or_gt_of_ne hIm with hneg | hpos
    · exact actual_upper_sameRadiusExitWedge_eventually_constant_neg_arg Q D C hdhi hInner hDisk
        hρR hρS hSmall (Complex.arg_neg_iff.mpr hneg) (ball_subset_closedBall hModel) hRayOff hTrueNeg
    · have hFalse (z : ℂ) (hz : 0 < (chart z).im) : ¬ W z := by
        rintro ⟨t,ht,hr,hL,hR⟩
        exact (not_lt_of_ge (Complex.arg_nonneg_iff.mpr hz.le)) (by simpa only [one_mul] using hR)
      have hImN : ∀ᶠ z in 𝓝 w, 0 < (chart z).im :=
        (Complex.continuous_im.continuousAt.comp hChart.continuousAt).tendsto.eventually (Ioi_mem_nhds hpos)
      exact hImN.mono fun z hz => iff_of_false (hFalse z hz) (hFalse w hpos)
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
