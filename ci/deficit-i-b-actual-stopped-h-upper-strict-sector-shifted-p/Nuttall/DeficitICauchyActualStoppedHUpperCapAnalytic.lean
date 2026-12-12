import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIPhysicalUpperLowerRightPAnalytic
import Mathlib.LinearAlgebra.Matrix.Adjugate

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
    (hq : 0<q) (hd : 0<d) (hρ : 0≤ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hw : w∈ball (cartPoint a b) Q.R) (hModel : chart w∈ball (0:ℂ) Q.S)
    (hIm : 0<(chart w).im) (hLip : (chart w).arg≠2*Real.pi/3)
    (hOff : w∉curvedCut b χ) (hClear : 128<d*w.re) :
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
  have hθ : 0≤l₀.arg := Complex.arg_nonneg_iff.mpr hIm.le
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
    (hn : 0<n) (hd : 0<d) (hρ : 0≤ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hw : w∈ball (cartPoint a b) Q.R) (hModel : F true w∈ball (0:ℂ) Q.S)
    (hIm : 0<(F true w).im) (hLip : (F true w).arg≠2*Real.pi/3)
    (hOff : w∉curvedCut b χ) (hClear : 128<d*w.re)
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

set_option maxHeartbeats 1600000 in
/-- Analyticity of the literal shifted P on a strict sector, with its genuine exit decision locally constant. -/
theorem actualD7UpperCircleValue_analyticAt_strictSector
    {q ρ a b d Xr δ Kmax L M dlo dhi : ℝ}
    {χ : ℝ→ℝ} {Lc chart C₁ C₂ φ : ℂ→ℂ} {w : ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) chart C₁ C₂ D.Z D.Z₁ 1)
    (hq : 0<q) (hd : 0<d) (hρ : 0≤ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hw : w∈ball (cartPoint a b) Q.R) (hModel : chart w∈ball (0:ℂ) Q.S)
    (hSlit : chart w ∈ slitPlane)
    (hAngN : (chart w).arg ≠ -(2*Real.pi/3)) (hAng0 : (chart w).arg ≠ 0)
    (hAngP : (chart w).arg ≠ 2*Real.pi/3)
    (hPhase : AnalyticAt ℂ φ w)
    (hWedge : ∀ᶠ z in 𝓝 w, physicalSameRadiusExitWedge chart (cartPoint a b) I 1 (2*ρ) z ↔
      physicalSameRadiusExitWedge chart (cartPoint a b) I 1 (2*ρ) w)
    (hOff : w∉curvedCut b χ) (hClear : 128<d*w.re) :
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
  have hqrt : 0 < (q^(2/3:ℝ):ℝ) := Real.rpow_pos_of_pos hq _
  have hζSlit : ζ l₀∈slitPlane := by
    rcases (Complex.mem_slitPlane_iff.mp hSlit) with h|h
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
        simpa only [ζ,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using mul_pos hqrt h))
    · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by
        simpa only [ζ,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using mul_ne_zero hqrt.ne' h))
  have hZ : D.Z l₀=w := C.left w (ball_subset_closedBall hw) (ball_subset_closedBall hModel)
  have hArg : ContinuousAt (fun z => (chart z).arg) w :=
    (Complex.continuousAt_arg hSlit).comp hChart.continuousAt
  have hSec := d7CircleTableSector_eventually_const hArg hAngN hAng0 hAngP
  let X : Bool := decide (physicalSameRadiusExitWedge chart A I 1 (2*ρ) w)
  let coef : ℂ→ℂ := fun z => d7ExitCoefficient (Complex.exp (weightLog d z)) (φ z) q
  have hModelN : ∀ᶠ z in 𝓝 w, chart z∈ball (0:ℂ) Q.S :=
    hChart.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hModel)
  have hPBase (z : ℂ) (hBack : D.Z (chart z)=z)
      (hS : d7CircleTableSector (chart z).arg=sector)
      (hW : physicalSameRadiusExitWedge chart A I 1 (2*ρ) z ↔ physicalSameRadiusExitWedge chart A I 1 (2*ρ) w) :
      d7ShiftExit X (base (chart z)) (coef z)=P z := by
    have hDec : decide (physicalSameRadiusExitWedge chart A I 1 (2*ρ) z)=X := by
      by_cases hwW : physicalSameRadiusExitWedge chart A I 1 (2*ρ) w
      · have hzW := hW.mpr hwW
        simp [X,hwW,hzW]
      · have hzW : ¬ physicalSameRadiusExitWedge chart A I 1 (2*ρ) z := fun Hz => hwW (hW.mp Hz)
        simp [X,hwW,hzW]
    have hArgZ : (ζ (chart z)).arg=(chart z).arg :=
      Complex.arg_real_mul _ hqrt
    change _ =d7ShiftExit (decide (physicalSameRadiusExitWedge chart A I 1 (2*ρ) z))
      (d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) z) (actualD7HalfWeightUnit d z)
        (d7CircleTableSector (chart z).arg) (ζ (chart z)) (chart z).arg) (coef z)
    rw [hDec,hS]
    simp only [base,N,F,hBack,hArgZ]
  have he : (fun z => d7ShiftExit X (base (chart z)) (coef z)) =ᶠ[𝓝 w] P := by
    filter_upwards [isOpen_ball.mem_nhds hw,hModelN,hSec,hWedge] with z hz hM hs hh
    exact hPBase z (C.left z (ball_subset_closedBall hz) (ball_subset_closedBall hM)) hs hh
  have hBase (i j : Fin 2) : AnalyticAt ℂ (fun z => base (chart z) i j) w := by
    have hb := physical_upper_fixed_sector_P_entry_analyticAt (q := q)
      sector hd hρ HT HS D (ball_subset_closedBall hModel) hζSlit
      (by rwa [hZ]) (by rwa [hZ]) i j
    have H : AnalyticAt ℂ (fun l => base l i j) l₀ := by
      simpa only [base,N,F,ζ,actualD7PhysicalParametrix_value] using hb
    exact H.comp hChart
  have hCoef : AnalyticAt ℂ coef w := by
    have hWL : AnalyticAt ℂ (weightLog d) w :=
      weightLog_analyticOnNhd_physical_domain hd w hClear
    change AnalyticAt ℂ (fun z => Complex.exp (weightLog d z) * Complex.exp ((q:ℂ)*φ z)) w
    have hScale : AnalyticAt ℂ (fun _ : ℂ => (q:ℂ)) w := analyticAt_const
    exact hWL.cexp.mul (hScale.mul hPhase).cexp
  constructor
  · intro i j
    apply AnalyticAt.congr _ (he.mono fun z hz => congrArg (fun M : Mat => M i j) hz)
    have hSh (i j : Fin 2) : AnalyticAt ℂ (fun z => d7ExitShear (coef z) i j) w := by
      fin_cases i <;> fin_cases j <;> simp [d7ExitShear] <;> first | exact hCoef | exact analyticAt_const
    cases hX : X
    · simpa only [hX,d7ShiftExit,Bool.false_eq_true,if_false] using hBase i j
    · simp only [hX,d7ShiftExit,if_true,Matrix.mul_apply,Fin.sum_univ_two]
      exact ((hBase i 0).mul (hSh 0 j)).add ((hBase i 1).mul (hSh 1 j))
  · rw [←hPBase w hZ rfl (Iff.rfl)]
    apply (Matrix.isUnit_iff_isUnit_det _).2
    rw [d7_exit_shift_det]
    exact (Matrix.isUnit_iff_isUnit_det _).1
      (d8D7PhysicalParametrix_unit (N l₀) (F l₀) sector (slitPlane_ne_zero hζSlit))

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actualD7UpperCircleValue_analyticAt_strictSector
