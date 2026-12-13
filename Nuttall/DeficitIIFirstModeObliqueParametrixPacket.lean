import Nuttall.DeficitIIFirstModeUpperRightAiryAnalytic
import Nuttall.DeficitIPhysicalUpperObliqueShiftInactive
import Nuttall.DeficitICauchyActualStoppedHOutwardChart

namespace Nuttall.DeficitII

open Complex Set Filter Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix BigOperators

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Fixed-sector analytic unit.
    Independent of the numerator and exit selector. -/
theorem firstMode_fixed_sector_parametrix_analytic_unit
    {a b d Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hd : 0 < d)
    {w : ℂ} {ζ : ℂ → ℂ}
    (hCut : w ∉ curvedCut b χ)
    (hDom : w ∈ firstModeLogDomain d)
    (s : Sector)
    (hζ : AnalyticAt ℂ ζ w)
    (hSlit : ζ w ∈ slitPlane) :
    let P := fun z =>
      d7PhysicalParametrix
        (firstModeOuterUnit a b d χ z)
        (firstModeHalfWeightUnit d z)
        s (ζ z) (ζ z).arg
    (∀ i j : Fin 2,
      AnalyticAt ℂ (fun z => P z i j) w) ∧
    IsUnit (P w) := by

  intro P

  let N := firstModeOuterUnit a b d χ
  let F := firstModeHalfWeightUnit d

  let t := fun z : ℂ =>
    Complex.exp (firstModeLog d z/2)

  have ht : AnalyticAt ℂ t w :=
    ((firstModeLog_analyticOnNhd hd w hDom).div_const
      (c:=(2:ℂ))).cexp'

  have hN := b19_outer_entries HS hCut

  have hF (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => (↑(F z):Mat) i j) w :=
    (b19_weight_entries ht
      (Complex.exp_ne_zero _) i j).1

  have hFi (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => (↑(F z)⁻¹:Mat) i j) w :=
    (b19_weight_entries ht
      (Complex.exp_ne_zero _) i j).2

  have hB (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => d7B0Inverse
          (ζ z) (ζ z).arg i j) w :=
    (physical_Airy_inverse_factors_analyticAt_principal
      hSlit i j).1.comp hζ

  have hT (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => d7RightInverse
          (ζ z) (ζ z).arg i j) w :=
    (physical_Airy_inverse_factors_analyticAt_principal
      hSlit i j).2.comp hζ

  have hA (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => physicalAiryMatrix
          (ζ z) s i j) w :=
    (physical_Airy_fixed_sector_matrix_entry_analyticAt
      s (ζ w) i j).comp hζ

  constructor

  · intro i j
    unfold P d7PhysicalParametrix
    exact b19_mul_entries
      (b19_mul_entries
        (b19_mul_entries
          (b19_mul_entries
            (b19_mul_entries hN hF) hB) hA) hT)
      hFi i j

  · exact b19_parametrix_isUnit
      (N w) (F w) s
      (Complex.slitPlane_ne_zero hSlit)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual upper-disk lower-oblique dispatch.

    Exports the fixed analytic unit and the
    literal unshifted sector selector.

    No phase identity or row cancellation
    is needed here. -/
theorem firstMode_lowerOblique_parametrix_packet
    (G : D10ActualStoppedContour)
    {q : ℕ}
    {a b d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    {F₁ F₂ Z Z₁ : ℂ → ℂ}
    (C : Chart G.Q (cartPoint a b)
      (G.F true) F₁ F₂ Z Z₁ 1)
    (hq : 0 < q)
    (hd : 0 < d)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    {v : ℂ}
    (hv : v ∈ ball (cartPoint a b) G.Q.R)
    (hModel : G.F true v ∈ ball (0:ℂ) G.Q.S)
    (hCut : v ∉ curvedCut b χ)
    (hDom : v ∈ firstModeLogDomain d)
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
    (hAngle : (G.F true v).arg= -(2*Real.pi/3))
    (φ : ℂ → ℂ) :
    let chart := G.F true
    let ζ := fun z : ℂ =>
      (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z
    let P := fun (s : Sector) z =>
      d7PhysicalParametrix
        (firstModeOuterUnit a b d χ z)
        (firstModeHalfWeightUnit d z)
        s (ζ z) (ζ z).arg
    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ chart φ
    (∀ i j : Fin 2,
      AnalyticAt ℂ
        (fun z => P .lowerRight z i j) v) ∧
    ζ v ≠ 0 ∧
    IsUnit (P .lowerRight v) ∧
    (∀ᶠ z in 𝓝 v,
      z ∈ ball (cartPoint a b) G.Q.R ∧
      chart z ∈ ball (0:ℂ) G.Q.S ∧
      chart z ∈ slitPlane ∧
      (chart z).arg < 0 ∧
      PU z=P (d7CircleTableSector (chart z).arg) z) := by

  classical
  intro chart ζ P PU

  let A := cartPoint a b

  have hChart : AnalyticAt ℂ chart v := by
    have H : DifferentiableOn ℂ chart
        (ball A G.Q.R) :=
      fun z hz => (C.forward z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
    exact H.analyticOnNhd isOpen_ball v hv

  have hθ : (chart v).arg < 0 := by
    change (G.F true v).arg < 0
    rw [hAngle]
    linarith only [Real.pi_pos]

  have hMi := Complex.arg_neg_iff.mp hθ

  have hSlit : chart v ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hMi.ne)

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  have hζ : AnalyticAt ℂ ζ v :=
    analyticAt_const.mul hChart

  have hζMi : (ζ v).im < 0 := by
    simpa [ζ,Complex.mul_im] using
      mul_neg_of_pos_of_neg
        (Real.rpow_pos_of_pos hqR (2/3:ℝ)) hMi

  have hζSlit : ζ v ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inr hζMi.ne)

  obtain ⟨hP,hUnit⟩ :=
    firstMode_fixed_sector_parametrix_analytic_unit
      HS hd hCut hDom .lowerRight hζ hζSlit

  refine ⟨hP,Complex.slitPlane_ne_zero hζSlit,
    hUnit,?_⟩

  -- Genuine outgoing reference from B20.
  -- No new radial anchor is selected.

  have hRef (s : ℝ) (hs : s ∈ Ioo 0 (2*ε^8)) :
      0 < (chart (A+s•I)).re := by

    let z := A+s•I

    have hn : ‖z-A‖=s := by
      simp [z,Complex.real_smul,Complex.norm_I,
        Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hs.1]

    have hzR : z ∈ closedBall A G.Q.R := by
      rw [mem_closedBall,dist_eq_norm,hn]
      exact hs.2.le.trans hρR

    have hzM : chart z ∈ closedBall (0:ℂ) G.Q.S := by
      rw [mem_closedBall,dist_zero_right]
      have H := C.forward_norm_le_dist_tip hzR
      rw [hn] at H
      exact H.trans
        ((mul_le_mul_of_nonneg_left hs.2.le
          G.Q.U_pos.le).trans hρS)

    have C' : Chart G.Q A chart F₁ F₂ Z Z₁
        (sideSign true) := C

    exact (C'.outward_vertical_forward_re
      (tip:=true) hs.1
      (by simp [z,Complex.real_smul,sideSign])
      hzR hzM).2

  have hInactive :=
    hChart.continuousAt.tendsto.eventually
      (physical_upper_oblique_shift_inactive_eventually
        hSlit false (by simpa using hAngle))

  have hArg :=
    (Complex.continuousAt_arg hSlit).comp
      hChart.continuousAt

  have hNegN : ∀ᶠ z in 𝓝 v, (chart z).arg < 0 :=
    hArg.tendsto.eventually (Iio_mem_nhds hθ)

  have hSlitN : ∀ᶠ z in 𝓝 v, chart z ∈ slitPlane :=
    hChart.continuousAt.tendsto.eventually
      (Complex.isOpen_slitPlane.mem_nhds hSlit)

  have hModelN : ∀ᶠ z in 𝓝 v,
      chart z ∈ ball (0:ℂ) G.Q.S :=
    hChart.continuousAt.tendsto.eventually
      (isOpen_ball.mem_nhds hModel)

  filter_upwards [
    isOpen_ball.mem_nhds hv,
    hModelN,hSlitN,hNegN,hInactive]
    with z hzR hzM hzS hzNeg hzInactive

  have hW : ¬ physicalSameRadiusExitWedge
      chart A I 1 (2*ε^8) z := by
    rintro ⟨s,hs,hr,hL,hU⟩
    exact hzInactive _ (hRef s hs)
      ⟨by simpa only [one_mul] using hL,
       by simpa only [one_mul] using hU⟩

  have hDec : decide (physicalSameRadiusExitWedge
      chart A I 1 (2*ε^8) z)=false := by
    simp [hW]

  have hArgZ : (ζ z).arg=(chart z).arg :=
    Complex.arg_real_mul _
      (Real.rpow_pos_of_pos hqR _)

  refine ⟨hzR,hzM,hzS,hzNeg,?_⟩

  change d7ShiftExit
    (decide (physicalSameRadiusExitWedge
      chart A I 1 (2*ε^8) z))
    (d7PhysicalParametrix
      (firstModeOuterUnit a b d χ z)
      (firstModeHalfWeightUnit d z)
      (d7CircleTableSector (chart z).arg)
      (ζ z) (chart z).arg)
    (d7ExitCoefficient
      (firstModePrefactor d z) (φ z) (q:ℝ)) =
    P (d7CircleTableSector (chart z).arg) z

  simp only [hDec,d7ShiftExit,
    Bool.false_eq_true,if_false,P,hArgZ]

end
end Nuttall.DeficitII
