import Nuttall.DeficitIIFirstModeUpperRightAiryAnalytic
import Nuttall.DeficitIPhysicalObliqueSeamCancel
import Nuttall.DeficitICauchyActualStoppedHOldAiryExit
import Nuttall.DeficitIPhysicalUpperExitHAnalyticBridge

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix BigOperators

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact cancellation at the SAME physical and
    model arguments, not merely on the ray.

    Both literal sector continuations are
    compared before taking any boundary limit. -/
theorem firstMode_upperOblique_samePoint
    (q p : ℕ)
    (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ)
    (c : Fin p → ℂ)
    (ell w ζ : ℂ)
    (hDom : w ∈ firstModeLogDomain d)
    (hζ : ζ ≠ 0) :
    let φ := phaseWithRoot a u h R lam ε w
      (curvedRoot a b χ w);
    let P := fun s : Sector =>
      d7PhysicalParametrix
        (firstModeOuterUnit a b d χ w)
        (firstModeHalfWeightUnit d w)
        s ζ ζ.arg;
    let S : Option Bool → Fin 2 → ℂ := fun region =>
      firstModeLensRow region
        q p a b u h R lam d ε χ c ell w;
    (-(4/3:ℂ)*d7PolarPower ‖ζ‖ ζ.arg (3/2)
      = (q:ℂ)*φ) →
    (S none ᵥ* (P .upperRight)⁻¹) =
      (S (some true) ᵥ* (P .upperLeft)⁻¹) := by

  intro φ P S hPhase

  let f := firstModePrefactor d w
  let t := Complex.exp (firstModeLog d w/2)

  let E :=
    (↑(firstModeOuterUnit a b d χ w) : Mat) *
      d7Weight t * d7B0Inverse ζ ζ.arg

  let D := d7Tail ζ ζ.arg t
  let Di := d7TailInverse ζ ζ.arg t

  let J := JumpAlgebra.lower
    ((f * Complex.exp ((q:ℂ)*φ))⁻¹)

  have ht : t ≠ 0 := Complex.exp_ne_zero _

  have hf : t^2 = f :=
    firstModeHalfWeight_sq hDom

  have hTail :
      Di * Ray.upperOblique.jump * D = J :=
    physicalOblique_d7_tail_jump
      true ζ ζ.arg t f φ q ht hf hPhase

  have hDD : D*Di = 1 :=
    (d7Tail_inverse_pair ζ ζ.arg t ht).1

  have hP (s : Sector) :
      P s = E*physicalAiryMatrix ζ s*D := by
    change
      ((↑(firstModeOuterUnit a b d χ w) : Mat) *
        d7Weight t * d7B0Inverse ζ ζ.arg *
        physicalAiryMatrix ζ s *
        d7RightInverse ζ ζ.arg *
        d7WeightInverse t) = _
    simp only [E, D, d7Tail, mul_assoc]

  have hPJ :
      P .upperRight = P .upperLeft * J := by

    rw [hP .upperRight, hP .upperLeft, ← hTail]

    change
      E * physicalAiryMatrix ζ
        Ray.upperOblique.plusSide * D =
      E * physicalAiryMatrix ζ
        Ray.upperOblique.minusSide * D *
          (Di * Ray.upperOblique.jump * D)

    rw [physicalAiryMatrix_jump ζ Ray.upperOblique]

    calc
      _ =
        E * physicalAiryMatrix ζ
          Ray.upperOblique.minusSide *
          (D*Di) * Ray.upperOblique.jump * D := by
            rw [hDD, mul_one]
            simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

  -- The numerator is a row, not an invertible
  -- matrix. Duplicate it only to apply D7's
  -- existing square-matrix cancellation lemma.

  let X (region : Option Bool) : Mat :=
    fun _ j => S region j

  have hK :
      (f*Complex.exp ((q:ℂ)*φ))⁻¹ =
        f⁻¹*Complex.exp (-((q:ℂ)*φ)) := by
    rw [mul_inv_rev, Complex.exp_neg, mul_comm]

  have hX :
      X none = X (some true) * J := by
    have hJ : J = JumpAlgebra.lower
        (f⁻¹*Complex.exp (-((q:ℂ)*φ))) :=
      congrArg JumpAlgebra.lower hK
    rw [hJ]
    apply Matrix.ext
    intro i j

    fin_cases j <;>
      simp [X, S, f, φ,
        firstModeLensRow,
        physicalSLensCoefficient,
        JumpAlgebra.lower,
        Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring

  -- Genuine units of the two literal parametrices.
  -- No unit assumption on X or the moment matrix.

  obtain ⟨Bm, hBm⟩ :=
    b19_parametrix_isUnit
      (firstModeOuterUnit a b d χ w)
      (firstModeHalfWeightUnit d w)
      .upperLeft hζ

  obtain ⟨Bp, hBp⟩ :=
    b19_parametrix_isUnit
      (firstModeOuterUnit a b d χ w)
      (firstModeHalfWeightUnit d w)
      .upperRight hζ

  have hBm' : (Bm : Mat) = P .upperLeft := hBm
  have hBp' : (Bp : Mat) = P .upperRight := hBp

  have hBJ : (Bp : Mat) = (Bm : Mat)*J := by
    rw [hBp', hBm']
    exact hPJ

  have hCancel :=
    d7_common_right_jump_cancel
      (X (some true)) (X none)
      Bm Bp J hX hBJ

  have hMat :
      X none * (P .upperRight)⁻¹ =
        X (some true) * (P .upperLeft)⁻¹ := by
    simpa only [Matrix.coe_units_inv, hBm', hBp']
      using hCancel

  funext j

  have H := congrArg
    (fun M : Mat => M 0 j) hMat

  simpa only [X, Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum] using H

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- One genuine holomorphic germ for the two
    strict faces of the upper oblique ray.

    The physical chart, stopped disks, c and ell
    are exactly those of firstModeStoppedH.

    The arbitrary representative on the artificial
    ray itself is deliberately not identified. -/
theorem firstModeStoppedH_upperOblique_common_germ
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
    (hTip : (G.E true).chart.tip = cartPoint a b)
    (hRad : ∀ tip : Bool, (G.E tip).ρ = ε^8)
    (hTube : ε^8 ≤ r)
    {w : ℂ}
    (hw : w ∈ ball (cartPoint a b) G.Q.R)
    (hModel : G.F true w ∈ ball (0:ℂ) G.Q.S)
    (hIn : ‖w-(G.E true).chart.tip‖ < (G.E true).ρ)
    (hOther : (G.E false).ρ <
      ‖w-(G.E false).chart.tip‖)
    (hSrc : w ∉ range (physicalMomentPoint a b χ))
    (hIm : w.im ≠ 0)
    (hModelIm : 0 < (G.F true w).im)
    (hBranch :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε (Z l)
          (curvedRoot a b χ (Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ)) :
    let chart := G.F true
    let ζ := fun z : ℂ =>
      (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z
    let P := fun (s : Sector) z =>
      d7PhysicalParametrix
        (firstModeOuterUnit a b d χ z)
        (firstModeHalfWeightUnit d z)
        s (ζ z) (ζ z).arg
    let S := fun region =>
      firstModeLensRow region
        q p a b u h R lam d ε χ c ell
    let H := firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c ell
    ∃ A : ℂ → Fin 2 → ℂ,
      (∀ j : Fin 2,
        AnalyticAt ℂ (fun z => A z j) w) ∧
      ∀ᶠ z in 𝓝 w,
        A z = S (some true) z ᵥ*
          (P .upperLeft z)⁻¹ ∧
        ((chart z).arg ≠ 2*Real.pi/3 →
          (H z).ofLp = A z) := by

  classical
  intro chart ζ P S H

  let φ := fun z : ℂ =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  let A := fun z : ℂ =>
    S none z ᵥ* (P .upperRight z)⁻¹

  have hb := HS.graph.height_pos

  have hEnds : χ (-b)=a ∧ χ b=a :=
    ⟨HS.graph.left_end, HS.graph.right_end⟩

  have hCut : w ∉ curvedCut b χ := by
    intro hz
    apply hSrc
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hz

  have hTipK : cartPoint a b ∈ curvedCut b χ := by
    change (cartPoint a b).im ∈ Icc (-b) b ∧
      (cartPoint a b).re = χ (cartPoint a b).im
    rw [cartPoint_im, cartPoint_re, hEnds.2]
    exact ⟨⟨by linarith only [hb], le_rfl⟩, rfl⟩

  have hDomain (z : ℂ)
      (hz : ‖z-(G.E true).chart.tip‖ <
        (G.E true).ρ) :
      z ∈ firstModeLogDomain d := by

    apply HS.tube_subset
    change infDist z (curvedCut b χ) < r

    have hz' : ‖z-cartPoint a b‖ < ε^8 := by
      simpa only [hTip, hRad] using hz

    have H₀ := infDist_le_dist_of_mem
      (x := z) hTipK

    rw [dist_eq_norm] at H₀

    exact (H₀.trans_lt hz').trans_le hTube

  have hChart : AnalyticAt ℂ chart w := by
    have H₀ : DifferentiableOn ℂ chart
        (ball (cartPoint a b) G.Q.R) :=
      fun z hz => (C.forward z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
    exact H₀.analyticOnNhd isOpen_ball w hw

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  have hζ : AnalyticAt ℂ ζ w :=
    analyticAt_const.mul hChart

  have hζIm (z : ℂ)
      (hz : 0 < (chart z).im) :
      0 < (ζ z).im := by
    simpa [ζ, Complex.mul_im] using
      mul_pos (Real.rpow_pos_of_pos hqR (2/3:ℝ)) hz

  have hζSlit : ζ w ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inr (hζIm w hModelIm).ne')

  -- Reuse the fixed-factor part of B19a.
  -- It remains valid on the oblique axis.

  let N := firstModeOuterUnit a b d χ
  let F := firstModeHalfWeightUnit d
  let t := fun z : ℂ =>
    Complex.exp (firstModeLog d z/2)

  have hLog :=
    firstModeLog_analyticOnNhd hd w (hDomain w hIn)

  have ht : AnalyticAt ℂ t w :=
    (hLog.div_const (c := (2:ℂ))).cexp'

  have hF (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => (↑(F z) : Mat) i j) w :=
    (b19_weight_entries ht
      (Complex.exp_ne_zero _) i j).1

  have hFi (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => (↑(F z)⁻¹ : Mat) i j) w :=
    (b19_weight_entries ht
      (Complex.exp_ne_zero _) i j).2

  have hN := b19_outer_entries HS hCut

  have hB (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => d7B0Inverse (ζ z) (ζ z).arg i j) w :=
    (physical_Airy_inverse_factors_analyticAt_principal
      hζSlit i j).1.comp hζ

  have hT (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => d7RightInverse (ζ z) (ζ z).arg i j) w :=
    (physical_Airy_inverse_factors_analyticAt_principal
      hζSlit i j).2.comp hζ

  have hAiry (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => physicalAiryMatrix
          (ζ z) .upperRight i j) w :=
    (physical_Airy_fixed_sector_matrix_entry_analyticAt
      .upperRight (ζ w) i j).comp hζ

  have hP (i j : Fin 2) :
      AnalyticAt ℂ (fun z => P .upperRight z i j) w := by
    unfold P d7PhysicalParametrix
    exact b19_mul_entries
      (b19_mul_entries
        (b19_mul_entries
          (b19_mul_entries
            (b19_mul_entries hN hF) hB) hAiry) hT)
      hFi i j

  have hUnit : IsUnit (P .upperRight w) :=
    b19_parametrix_isUnit (N w) (F w)
      .upperRight (Complex.slitPlane_ne_zero hζSlit)

  have hInv :=
    upper_nonsingular_matrix_inverse_entry_analyticAt
      hP
      ((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero

  -- The literal exterior-tag numerator is
  -- analytic even at the oblique-axis point.

  let e := physicalMellinOuterExponential
    a b u h R lam ε (q:ℝ) χ ell

  have hG :=
    actual_curvedG_and_phase_analytic_nonreal_off_cut
      (h := h) (R := R) (lam := lam) (ε := ε)
      hb hu HS.graph.graph_cont hEnds.1 hEnds.2
      (fun y hy => (HS.graph.graph_value y hy).1)
      hCut hIm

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

  have hS (j : Fin 2) :
      AnalyticAt ℂ (fun z => S none z j) w := by
    fin_cases j
    · have hU : AnalyticAt ℂ
          (fun z => Polynomial.eval z (kernelPolynomial c) / e z) w :=
        hPoly.div he he₀
      simpa [S, firstModeLensRow, firstModeNormalizedRow,
        physicalSLensCoefficient, e] using hU
    · change AnalyticAt ℂ
        (fun z => firstModeY₂ q p a b d ε χ c z * e z) w
      exact hY.mul he

  have hA (j : Fin 2) :
      AnalyticAt ℂ (fun z => A z j) w := by
    simp only [A, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
    exact ((hS 0).mul (hInv 0 j)).add
      ((hS 1).mul (hInv 1 j))

  refine ⟨A, hA, ?_⟩

  -- All geometry is preserved on a common
  -- ordinary two-dimensional neighborhood.

  have hImN : ∀ᶠ z in 𝓝 w,
      0 < (chart z).im :=
    (Complex.continuous_im.continuousAt.comp
      hChart.continuousAt).tendsto.eventually
        (Ioi_mem_nhds hModelIm)

  have hModelN : ∀ᶠ z in 𝓝 w,
      chart z ∈ ball (0:ℂ) G.Q.S :=
    hChart.continuousAt.tendsto.eventually
      (isOpen_ball.mem_nhds hModel)

  have hInN : ∀ᶠ z in 𝓝 w,
      ‖z-(G.E true).chart.tip‖ < (G.E true).ρ :=
    ((show Continuous (fun z : ℂ => ‖z-(G.E true).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually
      (Iio_mem_nhds hIn)

  have hOtherN : ∀ᶠ z in 𝓝 w,
      (G.E false).ρ < ‖z-(G.E false).chart.tip‖ :=
    ((show Continuous (fun z : ℂ => ‖z-(G.E false).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually
      (Ioi_mem_nhds hOther)

  filter_upwards [hImN, hModelN, hInN, hOtherN,
    isOpen_ball.mem_nhds hw]
    with z hzIm hzModel hzIn hzOther hzChart

  have hzSlit : chart z ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hzIm.ne')

  have hArgZ : (ζ z).arg = (chart z).arg :=
    Complex.arg_real_mul _
      (Real.rpow_pos_of_pos hqR _)

  have hzBack :
      Z (chart z) = z :=
    C.left z
      (ball_subset_closedBall hzChart)
      (ball_subset_closedBall hzModel)

  have hφ : φ z =
      -(4/3:ℂ)*(chart z)^(3/2:ℂ) := by
    simpa only [φ, hzBack] using
      hBranch (chart z)
        ⟨ball_subset_closedBall hzModel, hzSlit⟩

  have hScale :=
    d7_scaled_polar_three_halves
      (q:ℝ) hqR (Complex.slitPlane_ne_zero hzSlit)

  have hPhase :
      -(4/3:ℂ)*d7PolarPower
        ‖ζ z‖ (ζ z).arg (3/2) =
          (q:ℂ)*φ z := by
    rw [hArgZ]
    change
      -(4/3:ℂ)*d7PolarPower
        ‖(((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z‖
        (chart z).arg (3/2) = _
    rw [hScale, hφ]
    push_cast <;> ring

  have hzζ : ζ z ≠ 0 :=
    fun H₀ => by
      have hh := hζIm z hzIm
      rw [H₀, Complex.zero_im] at hh
      exact (lt_irrefl _ hh)

  have hCancel :
      A z = S (some true) z ᵥ* (P .upperLeft z)⁻¹ :=
    firstMode_upperOblique_samePoint
      q p a b u h R lam d ε χ c ell z (ζ z)
      (hDomain z hzIn) hzζ hPhase

  refine ⟨hCancel, ?_⟩
  intro hNotAxis

  have hθ : 0 ≤ (chart z).arg :=
    Complex.arg_nonneg_iff.mpr hzIm.le

  have hNeg :
      ¬ (chart z).arg < -(2*Real.pi/3) := by
    intro hh
    linarith only [hh, hθ, Real.pi_pos]

  have hExit :
      ¬ physicalSameRadiusExitWedge chart
        (cartPoint a b) I 1 (2*ε^8) z := by
    rintro ⟨v, hv, hr, hL, hR⟩
    exact (not_lt_of_ge hθ)
      (by simpa only [one_mul] using hR)

  have hDec :
      decide (physicalSameRadiusExitWedge chart
        (cartPoint a b) I 1 (2*ε^8) z) = false := by
    simp [hExit]

  have hPValue (s : Sector)
      (hs : d7CircleTableSector (chart z).arg = s) :
      firstModeUpperCircleValue
        (q:ℝ) (ε^8) a b d χ chart φ z = P s z := by

    change d7ShiftExit
      (decide (physicalSameRadiusExitWedge chart
        (cartPoint a b) I 1 (2*ε^8) z))
      (d7PhysicalParametrix
        (firstModeOuterUnit a b d χ z)
        (firstModeHalfWeightUnit d z)
        (d7CircleTableSector (chart z).arg)
        (ζ z) (chart z).arg)
      (d7ExitCoefficient
        (firstModePrefactor d z) (φ z) (q:ℝ)) =
      P s z

    simp only [hDec, hs, d7ShiftExit,
      Bool.false_eq_true, if_false, P, hArgZ]

  have hH :
      (H z).ofLp =
        S (endpointCircleLensRegion true (chart z)) z ᵥ*
          (firstModeUpperCircleValue
            (q:ℝ) (ε^8) a b d χ chart φ z)⁻¹ := by
    simp only [H, firstModeStoppedH,
      if_neg (not_lt_of_ge hzOther.le),
      if_pos hzIn, if_true,
      WithLp.ofLp_toLp, S, chart, φ]

  by_cases hlt : (chart z).arg < 2*Real.pi/3

  · -- Actual upperRight strict face.

    have hs :
        d7CircleTableSector (chart z).arg =
          .upperRight := by
      simp only [d7CircleTableSector, if_neg hNeg,
        if_neg (not_lt_of_ge hθ), if_pos hlt]

    have hreg :
        endpointCircleLensRegion true (chart z) =
          none := by
      simp only [endpointCircleLensRegion,
        if_neg (not_lt_of_ge hlt.le), if_neg hNeg]

    rw [hH, hreg, hPValue _ hs]

  · -- Actual upperLeft strict face.

    have hgt : 2*Real.pi/3 < (chart z).arg :=
      lt_of_le_of_ne (le_of_not_gt hlt) hNotAxis.symm

    have hs :
        d7CircleTableSector (chart z).arg =
          .upperLeft := by
      simp only [d7CircleTableSector, if_neg hNeg,
        if_neg (not_lt_of_ge hθ), if_neg hlt]

    have hreg :
        endpointCircleLensRegion true (chart z) =
          some true := by
      simp [endpointCircleLensRegion,
        hgt, endpointLensUpper]

    rw [hH, hreg, hPValue _ hs]

    exact hCancel.symm

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.firstMode_upperOblique_samePoint

#print axioms Nuttall.DeficitII.firstModeStoppedH_upperOblique_common_germ
