import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIPhysicalUpperLowerRightPAnalytic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Nuttall.DeficitICauchyActualStoppedHOldAiryExit

/-! Analyticity of one literal upper in-disk family of faces of the
actual stopped H. A positive model imaginary part rules out the
exit wedge in a whole neighborhood. The actual upper lip itself
is excluded; no analyticity of the entire cut disk is asserted. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Matrix Matrix.Norms.Operator Topology

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in
private theorem d8AnalyticMatInverse_entry {P : ℂ→Mat} {w : ℂ}
    (hP : ∀ i j : Fin 2, AnalyticAt ℂ (fun z => P z i j) w)
    (hdet : (P w).det≠0) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => ((P z)⁻¹) i j) w := by
  have hD : AnalyticAt ℂ (fun z => (P z).det) w := by
    simp only [Matrix.det_fin_two]
    exact ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))
  have hAdj : AnalyticAt ℂ (fun z => (P z).adjugate i j) w := by
    simp only [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact hP 1 1
    · exact (hP 0 1).neg
    · exact (hP 1 0).neg
    · exact hP 0 0
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  change AnalyticAt ℂ (((fun z : ℂ => (P z).det)⁻¹) *
    (fun z : ℂ => (P z).adjugate i j)) w
  exact (hD.inv hdet).mul hAdj

private theorem d8D7PhysicalParametrix_unit (N F : Matˣ) (S : Sector) {ζ : ℂ} (hζ : ζ≠0) :
    IsUnit (d7PhysicalParametrix N F S ζ ζ.arg) := by
  let B := d7B0Unit ζ ζ.arg hζ
  let T := d7RightUnit ζ ζ.arg
  have hA : IsUnit (physicalAiryMatrix ζ S) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [physicalAiryMatrix_det]; exact isUnit_one)
  rw [d7PhysicalParametrix_eq_units N F S ζ ζ.arg hζ]
  change IsUnit ((N:Mat)*(F:Mat)*(↑B⁻¹:Mat)*physicalAiryMatrix ζ S*(↑T⁻¹:Mat)*(↑F⁻¹:Mat))
  exact (((((N.isUnit.mul F.isUnit).mul (B⁻¹).isUnit).mul hA).mul (T⁻¹).isUnit).mul (F⁻¹).isUnit)

set_option maxHeartbeats 1600000 in
/-- The actual upper value, not a model or replacement matrix,
has analytic entries and a genuine inverse on this strict cap. -/
theorem actualD7UpperCircleValue_analyticAt_posModelIm
    {q ρ a b d Xr δ Kmax L M dlo dhi : ℝ}
    {χ : ℝ→ℝ} {Lc chart C₁ C₂ φ : ℂ→ℂ} {w : ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) chart C₁ C₂ D.Z D.Z₁ 1)
    (hq : 0 < q) (hd : 0 < d) (hρ : 0≤ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hw : w∈ball (cartPoint a b) Q.R) (hModel : chart w∈ball (0:ℂ) Q.S)
    (hIm : 0<(chart w).im) (hLip : (chart w).arg≠2*Real.pi/3)
    (hOff : w∉curvedCut b χ) (hClear : 128 < d*w.re) :
    let P := actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ
    (∀ i j : Fin 2, AnalyticAt ℂ (fun z => P z i j) w) ∧ IsUnit (P w) := by
  classical
  intro P
  let A := cartPoint a b
  let l₀ := chart w
  let ζ (l : ℂ) := ((q^(2/3:ℝ):ℝ):ℂ)*l
  let sector := d7CircleTableSector l₀.arg
  let N (l : ℂ) := actualD7OuterUnit a b d χ (deriv χ) (D.Z l)
  let F (l : ℂ) := actualD7HalfWeightUnit d (D.Z l)
  let base (l : ℂ) := d7PhysicalParametrix (N l) (F l) sector (ζ l) (ζ l).arg
  have hDiff : DifferentiableOn ℂ chart (ball A Q.R) :=
    fun z hz => (C.forward z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
  have hChart : AnalyticAt ℂ chart w := hDiff.analyticOnNhd isOpen_ball w hw
  have hSlit : l₀ ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hIm.ne')
  have hζIm : 0 < (ζ l₀).im := by
    simpa [ζ,Complex.mul_im] using mul_pos (Real.rpow_pos_of_pos hq (2/3:ℝ)) hIm
  have hζSlit : ζ l₀∈slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hζIm.ne')
  have hZ : D.Z l₀=w := C.left w (ball_subset_closedBall hw) (ball_subset_closedBall hModel)
  have hArg : ContinuousAt (fun z => (chart z).arg) w :=
    (Complex.continuousAt_arg hSlit).comp hChart.continuousAt
  have hθ : 0 ≤ l₀.arg := Complex.arg_nonneg_iff.mpr hIm.le
  have hθ₀ : l₀.arg≠0 := fun h => hIm.ne' ((Complex.arg_eq_zero_iff.mp h).2)
  have hThetaNeg : l₀.arg≠ -(2*Real.pi/3) := by
    intro h
    linarith only [h,hθ,Real.pi_pos]
  have hSec := d7CircleTableSector_eventually_const hArg hThetaNeg hθ₀ hLip
  have hImN : ∀ᶠ z in 𝓝 w, 0<(chart z).im :=
    (Complex.continuous_im.continuousAt.comp hChart.continuousAt).tendsto.eventually (Ioi_mem_nhds hIm)
  have hModelN : ∀ᶠ z in 𝓝 w, chart z∈ball (0:ℂ) Q.S :=
    hChart.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hModel)
  have hPBase (z : ℂ) (hBack : D.Z (chart z)=z)
      (hS : d7CircleTableSector (chart z).arg=sector) (hPos : 0<(chart z).im) :
      base (chart z)=P z := by
    have hW : ¬ physicalSameRadiusExitWedge chart A I 1 (2*ρ) z := by
      intro H
      obtain ⟨t,ht,hr,hL,hR⟩ := H
      exact (not_lt_of_ge (Complex.arg_nonneg_iff.mpr hPos.le)) (by simpa only [one_mul] using hR)
    have hDec : decide (physicalSameRadiusExitWedge chart A I 1 (2*ρ) z)=false := by simp [hW]
    have hArgZ : (ζ (chart z)).arg=(chart z).arg :=
      Complex.arg_real_mul _ (Real.rpow_pos_of_pos hq _)
    change base (chart z)=d7ShiftExit (decide (physicalSameRadiusExitWedge chart A I 1 (2*ρ) z))
      (d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) z) (actualD7HalfWeightUnit d z)
        (d7CircleTableSector (chart z).arg) (ζ (chart z)) (chart z).arg)
      (d7ExitCoefficient (Complex.exp (weightLog d z)) (φ z) q)
    rw [hDec,hS]
    simp only [d7ShiftExit,Bool.false_eq_true,if_false,base,N,F,hBack,hArgZ]
  have he : (fun z => base (chart z)) =ᶠ[𝓝 w] P := by
    filter_upwards [isOpen_ball.mem_nhds hw,hModelN,hSec,hImN] with z hz hM hs hI
    exact hPBase z (C.left z (ball_subset_closedBall hz) (ball_subset_closedBall hM)) hs hI
  constructor
  · intro i j
    have hb := physical_upper_fixed_sector_P_entry_analyticAt (q := q)
      sector hd hρ HT HS D (ball_subset_closedBall hModel) hζSlit
      (by rwa [hZ]) (by rwa [hZ]) i j
    have hBase : AnalyticAt ℂ (fun l => base l i j) l₀ := by
      simpa only [base,N,F,ζ,actualD7PhysicalParametrix_value] using hb
    exact (hBase.comp hChart).congr (he.mono fun z hz => congrArg (fun M : Mat => M i j) hz)
  · rw [←hPBase w hZ rfl hIm]
    exact d8D7PhysicalParametrix_unit (N l₀) (F l₀) sector (slitPlane_ne_zero hζSlit)

set_option maxHeartbeats 1100000 in
/-- Pointwise interior analytic receipt for the very same H used in
D9/D10. The input for S is its existing fixed-label analytic lemma. -/
theorem actualStoppedH_upper_positiveChartIm_entry_analyticAt
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool→ℂ→ℂ) (n p : ℕ)
    (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    {Xr δ Kmax L M dlo dhi : ℝ} {Lc : ℂ→ℂ} {w : ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) D.Z D.Z₁ 1)
    (hn : 0 < n) (hd : 0 < d) (hρ : 0≤ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hw : w∈ball (cartPoint a b) Q.R) (hModel : F true w∈ball (0:ℂ) Q.S)
    (hIm : 0<(F true w).im) (hLip : (F true w).arg≠2*Real.pi/3)
    (hOff : w∉curvedCut b χ) (hClear : 128 < d*w.re)
    (hIn : ‖w-(E true).chart.tip‖<(E true).ρ)
    (hOther : (E false).ρ<‖w-(E false).chart.tip‖)
    (hS : ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => physicalMellinLensRow (endpointCircleLensRegion true (F true w))
        n p a b u h R lam d ε χ c ell z j) w) (j : Fin 2) :
    AnalyticAt ℂ (fun z => (d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  let P := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
  let region := endpointCircleLensRegion true (F true w)
  let S := physicalMellinLensRow region n p a b u h R lam d ε χ c ell
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨hP,hUnit⟩ := actualD7UpperCircleValue_analyticAt_posModelIm (φ := φ)
    Q D C hnR hd hρ HT HS hw hModel hIm hLip hOff hClear
  have hDet : (P w).det≠0 := ((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero
  have hPinv := d8AnalyticMatInverse_entry hP hDet
  have hRow : AnalyticAt ℂ (fun z => (S z ᵥ* (P z)⁻¹) j) w := by
    simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    exact ((hS 0).mul (hPinv 0 j)).add ((hS 1).mul (hPinv 1 j))
  have hSlit : F true w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hIm.ne')
  have hFc := (C.forward w (ball_subset_closedBall hw)).1.continuousAt
  have hArg := (Complex.continuousAt_arg hSlit).comp hFc
  have hθ := Complex.arg_nonneg_iff.mpr hIm.le
  have hNeg : (F true w).arg≠ -(2*Real.pi/3) := by
    intro h
    linarith only [h,hθ,Real.pi_pos]
  have hReg := endpointCircleLensRegion_eventually_const true hArg hLip hNeg
  have hDiskN : ∀ᶠ z in 𝓝 w, ‖z-(E true).chart.tip‖<(E true).ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hIn)
  have hOtherN : ∀ᶠ z in 𝓝 w, (E false).ρ<‖z-(E false).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds hOther)
  apply hRow.congr
  filter_upwards [hReg,hDiskN,hOtherN] with z hzR hzIn hzOut
  have hHere := d8ActualStoppedH_inside E Q F n p a b u h R lam d ε ρ χ c ell true hzIn hzOut.le
  rw [hHere]
  change (S z ᵥ* (P z)⁻¹) j =
    (physicalMellinLensRow (endpointCircleLensRegion true (F true z))
      n p a b u h R lam d ε χ c ell z ᵥ* (P z)⁻¹) j
  rw [hzR]

set_option maxHeartbeats 1800000 in
/-- At a regular point on the literal old positive model axis the
shifted upper Airy value equals one fixed upper-right formula on a
full ordinary neighborhood, and the physical S label is none.
This supplies the analytic same-H completion at the artificial axis,
not merely equality of two radial traces. -/
theorem actualStoppedH_upper_old_positive_axis_analyticAt
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool→ℂ→ℂ) (n p : ℕ)
    (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    {Xr δ Kmax L M dlo dhi : ℝ} {Lc : ℂ→ℂ} {w : ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) D.Z D.Z₁ 1)
    (hn : 0 < n) (hd : 0 < d) (hρ : 0≤ρ) (hdhi : 0 < dhi)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hw : w∈ball (cartPoint a b) Q.R) (hModel : F true w∈ball (0:ℂ) Q.S)
    (hOld : (F true w).arg=0) (hPos : 0<(F true w).re)
    (hOff : w∉curvedCut b χ) (hClear : 128 < d*w.re)
    (hInner : 0<‖w-cartPoint a b‖) (hDisk : ‖w-cartPoint a b‖<ρ)
    (hρR : 2*ρ ≤ Q.R) (hρS : Q.U*(2*ρ) ≤ Q.S) (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8)
    (hTrueNeg : ∀ t∈Ioo 0 (2*ρ),
      ‖F true (cartPoint a b+t•I)‖=‖F true w‖ →
      (F true (cartPoint a b+t•I)).arg<0)
    (hIn : ‖w-(E true).chart.tip‖<(E true).ρ)
    (hOther : (E false).ρ<‖w-(E false).chart.tip‖)
    (hS : ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => physicalMellinLensRow none n p a b u h R lam d ε χ c ell z j) w) (j : Fin 2) :
    let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    (∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane, φ (D.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    AnalyticAt ℂ (fun z => (d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro φ hBranch
  let A := cartPoint a b
  let l₀ := F true w
  let ζ (l : ℂ) := (((n:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
  let N (l : ℂ) := actualD7OuterUnit a b d χ (deriv χ) (D.Z l)
  let f (l : ℂ) := actualD7HalfWeightUnit d (D.Z l)
  let base (l : ℂ) := d7PhysicalParametrix (N l) (f l) .upperRight (ζ l) (ζ l).arg
  let P := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
  let S := physicalMellinLensRow none n p a b u h R lam d ε χ c ell
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hDiff : DifferentiableOn ℂ (F true) (ball A Q.R) :=
    fun z hz => (C.forward z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
  have hChart : AnalyticAt ℂ (F true) w := hDiff.analyticOnNhd isOpen_ball w hw
  have hSlit : l₀∈slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hPos)
  have hζPos : 0 < (ζ l₀).re := by
    simpa [ζ,Complex.mul_re] using mul_pos (Real.rpow_pos_of_pos hnR (2/3:ℝ)) hPos
  have hζSlit : ζ l₀∈slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hζPos)
  have hZ : D.Z l₀=w := C.left w (ball_subset_closedBall hw) (ball_subset_closedBall hModel)
  have hG := actualD7UpperCircleValue_eventually_eq_upperRightAtOldExit
    (q:=(n:ℝ)) (d:=d) (χ:=χ) Q D C
    hnR hdhi hInner hDisk hρR hρS hSmall hOld hModel hPos hTrueNeg hBranch
  have hModelN : ∀ᶠ z in 𝓝 w, F true z∈ball (0:ℂ) Q.S :=
    hChart.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hModel)
  have he : (fun z => base (F true z)) =ᶠ[𝓝 w] P := by
    filter_upwards [isOpen_ball.mem_nhds hw,hModelN,hG] with z hz hM hP
    have hx := C.left z (ball_subset_closedBall hz) (ball_subset_closedBall hM)
    have ha : (ζ (F true z)).arg=(F true z).arg :=
      Complex.arg_real_mul _ (Real.rpow_pos_of_pos hnR _)
    simpa only [base,N,f,hx,ha,ζ] using hP.symm
  have hP (i k : Fin 2) : AnalyticAt ℂ (fun z => P z i k) w := by
    have hb := physical_upper_fixed_sector_P_entry_analyticAt (q := (n:ℝ))
      .upperRight hd hρ HT HS D (ball_subset_closedBall hModel) hζSlit
      (by rwa [hZ]) (by rwa [hZ]) i k
    have hBase : AnalyticAt ℂ (fun l => base l i k) l₀ := by
      simpa only [base,N,f,ζ,actualD7PhysicalParametrix_value] using hb
    exact (hBase.comp hChart).congr (he.mono fun z hz => congrArg (fun M : Mat => M i k) hz)
  have hUnit : IsUnit (P w) := by
    rw [← he.self_of_nhds]
    exact d8D7PhysicalParametrix_unit (N l₀) (f l₀) .upperRight (slitPlane_ne_zero hζSlit)
  have hDet : (P w).det≠0 := ((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero
  have hPinv := d8AnalyticMatInverse_entry hP hDet
  have hRow : AnalyticAt ℂ (fun z => (S z ᵥ* (P z)⁻¹) j) w := by
    simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    exact ((hS 0).mul (hPinv 0 j)).add ((hS 1).mul (hPinv 1 j))
  have hArg := (Complex.continuousAt_arg hSlit).comp hChart.continuousAt
  have hAnglePos : 0<2*Real.pi/3 := by linarith only [Real.pi_pos]
  have hp' : (F true w).arg≠2*Real.pi/3 := by rw [hOld]; exact hAnglePos.ne'
  have hm' : (F true w).arg≠ -(2*Real.pi/3) := by rw [hOld]; exact (neg_lt_zero.mpr hAnglePos).ne'
  have hTag : endpointCircleLensRegion true (F true w)=none := by
    simp only [endpointCircleLensRegion,hOld,not_lt_of_ge hAnglePos.le,
      not_lt_of_ge (neg_nonpos.mpr hAnglePos.le),if_false]
  have hReg := endpointCircleLensRegion_eventually_const true hArg hp' hm'
  have hDiskN : ∀ᶠ z in 𝓝 w, ‖z-(E true).chart.tip‖<(E true).ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hIn)
  have hOtherN : ∀ᶠ z in 𝓝 w, (E false).ρ<‖z-(E false).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds hOther)
  apply hRow.congr
  filter_upwards [hReg,hDiskN,hOtherN] with z hzR hzIn hzOut
  have hHere := d8ActualStoppedH_inside E Q F n p a b u h R lam d ε ρ χ c ell true hzIn hzOut.le
  rw [hHere]
  change (S z ᵥ* (P z)⁻¹) j =
    (physicalMellinLensRow (endpointCircleLensRegion true (F true z))
      n p a b u h R lam d ε ρ χ c ell z ᵥ* (P z)⁻¹) j
  rw [hzR,hTag]

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actualStoppedH_upper_old_positive_axis_analyticAt
