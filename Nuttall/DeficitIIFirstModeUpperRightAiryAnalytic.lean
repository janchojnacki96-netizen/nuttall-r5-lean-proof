import Nuttall.DeficitIIFirstModeCauchyAnalytic
import Nuttall.DeficitIPhysicalUpperLowerRightPAnalytic
import Nuttall.DeficitICauchyActualStoppedHUpperCapAnalytic
import Nuttall.DeficitIPhysicalCurvedGOffCut
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix BigOperators

noncomputable section

set_option autoImplicit false

theorem b19_mul_entries
    {A B : ℂ → Mat} {w : ℂ}
    (hA : ∀ i j : Fin 2,
      AnalyticAt ℂ (fun z => A z i j) w)
    (hB : ∀ i j : Fin 2,
      AnalyticAt ℂ (fun z => B z i j) w)
    (i j : Fin 2) :
    AnalyticAt ℂ
      (fun z => (A z * B z) i j) w := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add
    ((hA i 1).mul (hB 1 j))

theorem b19_weight_entries
    {f : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticAt ℂ f w)
    (h₀ : f w ≠ 0)
    (i j : Fin 2) :
    AnalyticAt ℂ
      (fun z => d7Weight (f z) i j) w ∧
    AnalyticAt ℂ
      (fun z => d7WeightInverse (f z) i j) w := by
  constructor
  · fin_cases i <;> fin_cases j
    · exact hf
    · exact analyticAt_const
    · exact analyticAt_const
    · exact hf.inv h₀
  · fin_cases i <;> fin_cases j
    · exact hf.inv h₀
    · exact analyticAt_const
    · exact analyticAt_const
    · exact hf

private theorem b19_inverse_entries
    {P : ℂ → Mat} {w : ℂ}
    (hP : ∀ i j : Fin 2,
      AnalyticAt ℂ (fun z => P z i j) w)
    (hdet : (P w).det ≠ 0)
    (i j : Fin 2) :
    AnalyticAt ℂ
      (fun z => ((P z)⁻¹) i j) w := by

  have hD : AnalyticAt ℂ
      (fun z => (P z).det) w := by
    simp only [Matrix.det_fin_two]
    exact ((hP 0 0).mul (hP 1 1)).sub
      ((hP 0 1).mul (hP 1 0))

  have hAdj : AnalyticAt ℂ
      (fun z => (P z).adjugate i j) w := by
    simp only [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact hP 1 1
    · exact (hP 0 1).neg
    · exact (hP 1 0).neg
    · exact hP 0 0

  simp only [Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.smul_apply, smul_eq_mul]

  change AnalyticAt ℂ
    (((fun z : ℂ => (P z).det)⁻¹) *
      (fun z : ℂ => (P z).adjugate i j)) w

  exact (hD.inv hdet).mul hAdj

/-- Genuine unit property of the literal Airy
    factorization. No moment determinant enters. -/
theorem b19_parametrix_isUnit
    (N F : Matˣ) (sector : Sector)
    {ζ : ℂ} (hζ : ζ ≠ 0) :
    IsUnit
      (d7PhysicalParametrix N F sector ζ ζ.arg) := by

  let B := d7B0Unit ζ ζ.arg hζ
  let T := d7RightUnit ζ ζ.arg

  have hA : IsUnit
      (physicalAiryMatrix ζ sector) :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (by rw [physicalAiryMatrix_det]; exact isUnit_one)

  rw [d7PhysicalParametrix_eq_units
    N F sector ζ ζ.arg hζ]

  change IsUnit
    ((N : Mat) * (F : Mat) *
      (↑B⁻¹ : Mat) * physicalAiryMatrix ζ sector *
      (↑T⁻¹ : Mat) * (↑F⁻¹ : Mat))

  exact (((((N.isUnit.mul F.isUnit).mul
    (B⁻¹).isUnit).mul hA).mul
    (T⁻¹).isUnit).mul (F⁻¹).isUnit)

/-- Analyticity of the actual first-mode outer unit,
    using the signed Szego theorem B18a. -/
theorem b19_outer_entries
    {a b d Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    {w : ℂ} (hoff : w ∉ curvedCut b χ)
    (i j : Fin 2) :
    AnalyticAt ℂ
      (fun z =>
        (↑(firstModeOuterUnit a b d χ z) : Mat)
          i j) w := by

  let γ := curvedGamma a b χ
  let D := szegoFunction a b χ (deriv χ)
    (firstModeLog d)
  let Dinf := szegoInfinity a b χ (deriv χ)
    (firstModeLog d)

  have hγ : AnalyticAt ℂ γ w := by
    have H : DifferentiableOn ℂ γ
        (curvedCut b χ)ᶜ := by
      intro z hz
      exact (curvedGamma_global_diff
        HS.graph.height_pos HS.graph.graph_cont
        HS.graph.left_end HS.graph.right_end
        (fun y hy => (HS.graph.graph_value y hy).1)
        hz).differentiableWithinAt
    exact H.analyticOnNhd
      (curvedCut_closed HS.graph.graph_cont).isOpen_compl
      w hoff

  have hD : AnalyticAt ℂ D w :=
    firstModeSzego_analyticOnNhd_signed HS w hoff

  have hΓ (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => JumpAlgebra.gaugeInv (γ z) i j) w :=
    (b19_weight_entries hγ
      (curvedGamma_ne_zero a b χ w) i j).1

  have hGD (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => JumpAlgebra.gauge (D z) i j) w :=
    (b19_weight_entries hD
      (Complex.exp_ne_zero _) i j).2

  have hC₀ (i j : Fin 2) :
      AnalyticAt ℂ
        (fun _ : ℂ => outerBasis i j) w :=
    analyticAt_const

  have hC₁ (i j : Fin 2) :
      AnalyticAt ℂ
        (fun _ : ℂ => outerBasisInv i j) w :=
    analyticAt_const

  have hInf (i j : Fin 2) :
      AnalyticAt ℂ
        (fun _ : ℂ => JumpAlgebra.gaugeInv Dinf i j) w :=
    analyticAt_const

  have hM := b19_mul_entries
    (b19_mul_entries hC₀ hΓ) hC₁

  change AnalyticAt ℂ
    (fun z =>
      (JumpAlgebra.gaugeInv Dinf *
        (outerBasis * JumpAlgebra.gaugeInv (γ z) *
          outerBasisInv) *
        JumpAlgebra.gauge (D z)) i j) w

  exact b19_mul_entries
    (b19_mul_entries hInf hM) hGD i j

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- B19a: actual stopped first-mode H in the strict
    upper-right interior Airy cell.

    Same G.E, G.Q, G.F, coefficient vector c,
    normalization ell and radius epsilon^8.

    No hRep, boundary values or moment
    nonsingularity assumptions. -/
theorem firstModeStoppedH_upperRight_analyticAt
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {F₁ F₂ Z Z₁ : ℂ → ℂ}
    (C : Chart G.Q (cartPoint a b)
      (G.F true) F₁ F₂ Z Z₁ 1)
    (c : Fin p → ℂ) (ell : ℂ)
    (hq : 0 < q) (hd : 0 < d) (hu : 0 < u)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hTip : (G.E true).chart.tip = cartPoint a b)
    (hRad : ∀ tip : Bool, (G.E tip).ρ = ε^8)
    (hTube : ε^8 ≤ r)
    {w : ℂ}
    (hw : w ∈ ball (cartPoint a b) G.Q.R)
    (hIn : ‖w-(G.E true).chart.tip‖ < (G.E true).ρ)
    (hOther : (G.E false).ρ <
      ‖w-(G.E false).chart.tip‖)
    (hSrc : w ∉ range (physicalMomentPoint a b χ))
    (hIm : w.im ≠ 0)
    (hModelIm : 0 < (G.F true w).im)
    (hUpper : (G.F true w).arg < 2*Real.pi/3)
    (j : Fin 2) :
    AnalyticAt ℂ
      (fun z => (firstModeStoppedH
        G q p a b u h R lam d ε (ε^8)
        χ c ell z).ofLp j) w := by

  classical

  have hb := HS.graph.height_pos

  have hEnds : χ (-b) = a ∧ χ b = a :=
    ⟨HS.graph.left_end, HS.graph.right_end⟩

  have hCut : w ∉ curvedCut b χ := by
    intro hz
    apply hSrc
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hz

  -- Literal log-domain membership from the
  -- actual disk and B14's Szego tube.

  have hTipK : cartPoint a b ∈ curvedCut b χ := by
    refine ⟨?_, ?_⟩
    · rw [cartPoint_im]
      exact ⟨by linarith only [hb], le_rfl⟩
    · simp [cartPoint_re, cartPoint_im, hEnds.2]

  have hInner : ‖w-cartPoint a b‖ < ε^8 := by
    simpa only [hTip, hRad] using hIn

  have hTub : w ∈ physicalCutTube
      (curvedCut b χ) r := by
    change infDist w (curvedCut b χ) < r
    have H := infDist_le_dist_of_mem
      (x := w) hTipK
    rw [dist_eq_norm] at H
    exact ((H.trans_lt hInner).trans_le hTube)

  have hDom := HS.tube_subset hTub

  -- Analyticity of the very same physical chart.

  let chart := G.F true

  have hChart : AnalyticAt ℂ chart w := by
    have H : DifferentiableOn ℂ chart
        (ball (cartPoint a b) G.Q.R) :=
      fun z hz => (C.forward z
        (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
    exact H.analyticOnNhd isOpen_ball w hw

  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq

  let ζ (z : ℂ) := ((q^(2/3:ℝ):ℝ):ℂ)*chart z
  let N := firstModeOuterUnit a b d χ
  let F := firstModeHalfWeightUnit d

  let base (z : ℂ) :=
    d7PhysicalParametrix (N z) (F z)
      .upperRight (ζ z) (ζ z).arg

  have hζ : AnalyticAt ℂ ζ w :=
    analyticAt_const.mul hChart

  have hζIm : 0 < (ζ w).im := by
    simpa [ζ, chart, Complex.mul_im] using
      mul_pos (Real.rpow_pos_of_pos hqR (2/3:ℝ))
        hModelIm

  have hζSlit : ζ w ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hζIm.ne')

  -- Actual half-weight factors.

  let fhalf (z : ℂ) :=
    Complex.exp (firstModeLog d z/2)

  have hLog :=
    firstModeLog_analyticOnNhd hd w hDom

  have hHalf : AnalyticAt ℂ fhalf w :=
    (hLog.div_const (c := (2:ℂ))).cexp'

  have hF (i k : Fin 2) :
      AnalyticAt ℂ
        (fun z => (↑(F z) : Mat) i k) w :=
    (b19_weight_entries hHalf
      (Complex.exp_ne_zero _) i k).1

  have hFi (i k : Fin 2) :
      AnalyticAt ℂ
        (fun z => (↑(F z)⁻¹ : Mat) i k) w :=
    (b19_weight_entries hHalf
      (Complex.exp_ne_zero _) i k).2

  have hN := b19_outer_entries HS hCut

  -- Reuse the two requested Airy producers.

  have hB (i k : Fin 2) :
      AnalyticAt ℂ
        (fun z => d7B0Inverse (ζ z) (ζ z).arg i k)
        w :=
    (physical_Airy_inverse_factors_analyticAt_principal
      hζSlit i k).1.comp hζ

  have hT (i k : Fin 2) :
      AnalyticAt ℂ
        (fun z => d7RightInverse (ζ z) (ζ z).arg i k)
        w :=
    (physical_Airy_inverse_factors_analyticAt_principal
      hζSlit i k).2.comp hζ

  have hA (i k : Fin 2) :
      AnalyticAt ℂ
        (fun z => physicalAiryMatrix
          (ζ z) .upperRight i k) w :=
    (physical_Airy_fixed_sector_matrix_entry_analyticAt
      .upperRight (ζ w) i k).comp hζ

  have hBase (i k : Fin 2) :
      AnalyticAt ℂ (fun z => base z i k) w := by
    unfold base d7PhysicalParametrix
    exact b19_mul_entries
      (b19_mul_entries
        (b19_mul_entries
          (b19_mul_entries
            (b19_mul_entries hN hF) hB) hA) hT)
      hFi i k

  have hUnit : IsUnit (base w) :=
    b19_parametrix_isUnit (N w) (F w) .upperRight
      (Complex.slitPlane_ne_zero hζSlit)

  have hDet : (base w).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero

  have hInv := b19_inverse_entries hBase hDet

  -- Literal normalized row, not an abstract
  -- replacement holomorphic row.

  let e := physicalMellinOuterExponential
    a b u h R lam ε (q:ℝ) χ ell

  have hG :=
    actual_curvedG_and_phase_analytic_nonreal_off_cut
      (h := h) (R := R) (lam := lam) (ε := ε)
      hb hu HS.graph.graph_cont hEnds.1 hEnds.2
      hRight hCut hIm

  have he : AnalyticAt ℂ e w := by
    change AnalyticAt ℂ
      (fun z => Complex.exp
        (((q:ℝ):ℂ) *
          (localG u h R lam ε z
            (rootSheet a u z (curvedRoot a b χ z))
            - ell/2))) w
    exact (analyticAt_const.mul
      (hG.1.sub analyticAt_const)).cexp'

  have he₀ : e w ≠ 0 := Complex.exp_ne_zero _

  have hPoly : AnalyticAt ℂ
      (fun z => (kernelPolynomial c).eval z) w :=
    (AnalyticOnNhd.eval_polynomial
      (𝕜 := ℂ) (kernelPolynomial c)) w (mem_univ _)

  have hY :=
    firstModeY₂_analyticOnNhd_signed c hb
      HS.graph.graph_cont hEnds hI w hSrc

  let S := firstModeLensRow none
    q p a b u h R lam d ε χ c ell

  have hS (i : Fin 2) :
      AnalyticAt ℂ (fun z => S z i) w := by
    fin_cases i
    · have H : AnalyticAt ℂ (fun z => Polynomial.eval z (kernelPolynomial c) / e z) w := hPoly.div he he₀
      simpa [S, firstModeLensRow, firstModeNormalizedRow, physicalSLensCoefficient, e] using H
    · change AnalyticAt ℂ (fun z => firstModeY₂ q p a b d ε χ c z * e z) w
      exact hY.mul he

  have hRow : AnalyticAt ℂ
      (fun z => (S z ᵥ* (base z)⁻¹) j) w := by
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact ((hS 0).mul (hInv 0 j)).add
      ((hS 1).mul (hInv 1 j))

  -- Derive the actual selectors on one neighborhood.

  have hSlit : chart w ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inr hModelIm.ne')

  have hArg :=
    (Complex.continuousAt_arg hSlit).comp
      hChart.continuousAt

  have hImN : ∀ᶠ z in 𝓝 w, 0 < (chart z).im :=
    (Complex.continuous_im.continuousAt.comp
      hChart.continuousAt).tendsto.eventually
        (Ioi_mem_nhds hModelIm)

  have hUpperN : ∀ᶠ z in 𝓝 w,
      (chart z).arg < 2*Real.pi/3 :=
    hArg.tendsto.eventually (Iio_mem_nhds hUpper)

  have hDiskN : ∀ᶠ z in 𝓝 w,
      ‖z-(G.E true).chart.tip‖ < (G.E true).ρ :=
    ((show Continuous (fun z : ℂ => ‖z-(G.E true).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually (Iio_mem_nhds hIn)

  have hOtherN : ∀ᶠ z in 𝓝 w,
      (G.E false).ρ < ‖z-(G.E false).chart.tip‖ :=
    ((show Continuous (fun z : ℂ => ‖z-(G.E false).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually (Ioi_mem_nhds hOther)

  let φ (z : ℂ) :=
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  apply hRow.congr

  filter_upwards [hImN, hUpperN, hDiskN, hOtherN]
    with z hzIm hzUpper hzIn hzOther

  have hθ : 0 ≤ (chart z).arg :=
    Complex.arg_nonneg_iff.mpr hzIm.le

  have hNeg : ¬ (chart z).arg < -(2*Real.pi/3) := by
    intro H
    linarith only [H, hθ, Real.pi_pos]

  have hSector :
      d7CircleTableSector (chart z).arg =
        .upperRight := by
    simp only [d7CircleTableSector,
      if_neg hNeg, if_neg (not_lt_of_ge hθ),
      if_pos hzUpper]

  have hRegion :
      endpointCircleLensRegion true (chart z) =
        none := by
    simp only [endpointCircleLensRegion,
      if_neg (not_lt_of_ge hzUpper.le), if_neg hNeg]

  -- A positive model imaginary part excludes
  -- the actual upper exit wedge.

  have hExit :
      ¬ physicalSameRadiusExitWedge chart
        (cartPoint a b) I 1 (2*ε^8) z := by
    intro H
    obtain ⟨t, ht, hr, hL, hR⟩ := H
    exact (not_lt_of_ge hθ)
      (by simpa only [one_mul] using hR)

  have hDec : decide (physicalSameRadiusExitWedge
      chart (cartPoint a b) I 1 (2*ε^8) z) = false := by
    simp [hExit]

  have hArgZ : (ζ z).arg = (chart z).arg :=
    Complex.arg_real_mul _
      (Real.rpow_pos_of_pos hqR _)

  have hP : firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ chart φ z =
        base z := by

    change d7ShiftExit
      (decide (physicalSameRadiusExitWedge chart
        (cartPoint a b) I 1 (2*ε^8) z))
      (d7PhysicalParametrix (N z) (F z)
        (d7CircleTableSector (chart z).arg)
        (ζ z) (chart z).arg)
      (d7ExitCoefficient
        (firstModePrefactor d z) (φ z) (q:ℝ)) =
      base z

    simp only [hDec, hSector, d7ShiftExit,
      Bool.false_eq_true, if_false, base, hArgZ]

  -- Finally return to the exact stopped H of B14D.

  simp only [firstModeStoppedH,
    if_neg (not_lt_of_ge hzOther.le),
    if_pos hzIn, if_true, WithLp.ofLp_toLp]

  change (S z ᵥ* (base z)⁻¹) j =
    (firstModeLensRow
      (endpointCircleLensRegion true (chart z))
      q p a b u h R lam d ε χ c ell z
      ᵥ* (firstModeUpperCircleValue
        (q:ℝ) (ε^8) a b d χ chart φ z)⁻¹) j

  rw [hRegion, hP]

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.firstModeStoppedH_upperRight_analyticAt
