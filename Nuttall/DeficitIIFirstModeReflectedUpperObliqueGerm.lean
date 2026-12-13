import Nuttall.DeficitIIFirstModeReflectedUpperObliquePoint
import Nuttall.DeficitIIFirstModeObliqueParametrixPacket
import Nuttall.DeficitIActualInternalAiryInterfacesReflection

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterWeight
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix BigOperators ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- Pointwise admission to the signed logarithmic
    domain supplies an ordinary open neighborhood. -/
private theorem b30_logDomain_near
    {d : ℝ} (hd : 0 < d) {w : ℂ}
    (hw : w ∈ firstModeLogDomain d) :
    ∀ᶠ z in 𝓝 w, z ∈ firstModeLogDomain d := by

  change w ∈ slitPlane ∧
    ratFactor d w ∈ slitPlane ∧
    gammaFactor d w ∈ slitPlane at hw

  obtain ⟨hr,hg⟩ :=
    firstMode_factors_analyticAt hd hw.1

  filter_upwards [
    Complex.isOpen_slitPlane.mem_nhds hw.1,
    hr.continuousAt.tendsto.eventually
      (Complex.isOpen_slitPlane.mem_nhds hw.2.1),
    hg.continuousAt.tendsto.eventually
      (Complex.isOpen_slitPlane.mem_nhds hw.2.2)]
    with z hz hR hG

  exact ⟨hz,hR,hG⟩

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Common analytic germ of the last reflected
    oblique, on both strict physical faces.

    The literal seam value is deliberately
    excluded from the equality conclusion. -/
theorem firstModeStoppedH_lower_negativeOblique_common_germ
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    {FU₁ FU₂ FL₁ FL₂ ZU ZU₁ ZL ZL₁ : ℂ → ℂ}
    (CU : Chart G.Q (cartPoint a b)
      (G.F true) FU₁ FU₂ ZU ZU₁ 1)
    (CL : Chart G.Q (cartPoint a (-b))
      (G.F false) FL₁ FL₂ ZL ZL₁ (-1))
    (hInv : ∀ l ∈ ball (0:ℂ) G.Q.S,
      ZL (conj l)=conj (ZU l))
    (c : Fin p → ℂ) (ell : ℂ)
    (hq : 0 < q) (hd : 0 < d) (hu : 0 < u)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hEven : ∀ y ∈ Icc (-b) b,
      χ (-y)=χ y)
    {w : ℂ}
    (hv : conj w ∈ ball (cartPoint a b) G.Q.R)
    (hModel : G.F true (conj w) ∈
      ball (0:ℂ) G.Q.S)
    (hCut : conj w ∉ curvedCut b χ)
    (hDU : conj w ∈ firstModeLogDomain d)
    (hDL : w ∈ firstModeLogDomain d)
    (hSrc : w ∉ range (physicalMomentPoint a b χ))
    (hIm : w.im ≠ 0)
    (hIn : ‖w-(G.E false).chart.tip‖ <
      (G.E false).ρ)
    (hAngleL : (G.F false w).arg =
      -(2*Real.pi/3))
    (hBranch :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε (ZU l)
          (curvedRoot a b χ (ZU l)) =
            -(4/3:ℂ)*l^(3/2:ℂ)) :
    ∃ A : ℂ → Fin 2 → ℂ,
      (∀ j, AnalyticAt ℂ (fun z => A z j) w) ∧
      (∀ᶠ z in 𝓝 w,
        (G.F false z).arg ≠ -(2*Real.pi/3) →
        (firstModeStoppedH
          G q p a b u h R lam d ε (ε^8)
          χ c ell z).ofLp=A z) := by

  classical

  let chart := G.F true

  let ζ := fun z : ℂ =>
    (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z

  let φ := fun z =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  let P := fun (s : Sector) z =>
    d7PhysicalParametrix
      (firstModeOuterUnit a b d χ z)
      (firstModeHalfWeightUnit d z)
      s (ζ z) (ζ z).arg

  let PU := firstModeUpperCircleValue
    (q:ℝ) (ε^8) a b d χ chart φ

  let PL := fun s => lowerParametrixReflection (P s)

  let S := fun region =>
    firstModeLensRow region
      q p a b u h R lam d ε χ c ell

  let H := firstModeStoppedH
    G q p a b u h R lam d ε (ε^8) χ c ell

  let A := fun z =>
    S none z ᵥ* (PL .upperRight z)⁻¹

  -- Actual chart reflection at the base point.

  have hForward :
      G.F false w=conj (chart (conj w)) :=
    actual_forward_chart_conj_of_common_model_inverse
      CU CL hInv (ball_subset_closedBall hv) hModel

  have hNegL : (G.F false w).arg < 0 := by
    rw [hAngleL]
    linarith only [Real.pi_pos]

  have hMi : 0 < (chart (conj w)).im := by
    have H := Complex.arg_neg_iff.mp hNegL
    rw [hForward,Complex.conj_im] at H
    linarith only [H]

  have hChart : AnalyticAt ℂ chart (conj w) := by
    have D : DifferentiableOn ℂ chart
        (ball (cartPoint a b) G.Q.R) :=
      fun z hz => (CU.forward z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
    exact D.analyticOnNhd isOpen_ball _ hv

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  have hζ : AnalyticAt ℂ ζ (conj w) :=
    analyticAt_const.mul hChart

  have hζMi : 0 < (ζ (conj w)).im := by
    simpa [ζ,Complex.mul_im] using
      mul_pos
        (Real.rpow_pos_of_pos hqR (2/3:ℝ)) hMi

  have hζSlit : ζ (conj w) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hζMi.ne')

  -- Fixed upperRight analytic unit: B25 + B22.

  obtain ⟨hP,hUnit⟩ :=
    firstMode_fixed_sector_parametrix_analytic_unit
      HS hd hCut hDU .upperRight hζ hζSlit

  obtain ⟨hPL,hUL⟩ :=
    b22_reflected_P_analytic_unit
      (P .upperRight) hP hUnit

  have hPinv :=
    upper_nonsingular_matrix_inverse_entry_analyticAt
      hPL ((Matrix.isUnit_iff_isUnit_det _).1 hUL).ne_zero

  have hS (j : Fin 2) :
      AnalyticAt ℂ (fun z => S none z j) w :=
    firstMode_fixed_lensRow_analyticAt
      (q:=q) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      HS hd hu c ell none hI hSrc hIm
      (Or.inl rfl) j

  have hA (j : Fin 2) :
      AnalyticAt ℂ (fun z => A z j) w := by
    simp only [A,Matrix.vecMul,dotProduct,
      Fin.sum_univ_two]
    exact ((hS 0).mul (hPinv 0 j)).add
      ((hS 1).mul (hPinv 1 j))

  refine ⟨A,hA,?_⟩

  -- One genuine neighborhood for all guards.

  have hConj : Tendsto (conj : ℂ → ℂ)
      (𝓝 w) (𝓝 (conj w)) :=
    Complex.continuous_conj.tendsto w

  have hMiN := hConj.eventually
    ((Complex.continuous_im.continuousAt.comp
      hChart.continuousAt).tendsto.eventually
        (Ioi_mem_nhds hMi))

  have hModelN := hConj.eventually
    (hChart.continuousAt.tendsto.eventually
      (isOpen_ball.mem_nhds hModel))

  have hCutN := hConj.eventually
    ((curvedCut_closed HS.graph.graph_cont).isOpen_compl.mem_nhds hCut)

  have hImN : ∀ᶠ z in 𝓝 w, z.im ≠ 0 :=
    Complex.continuous_im.continuousAt.tendsto.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds
        (show w.im ∈ ({0}:Set ℝ)ᶜ from hIm))

  have hInN : ∀ᶠ z in 𝓝 w,
      ‖z-(G.E false).chart.tip‖ < (G.E false).ρ :=
    ((show Continuous (fun z : ℂ =>
      ‖z-(G.E false).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually
        (Iio_mem_nhds hIn)

  filter_upwards [
    hConj.eventually (isOpen_ball.mem_nhds hv),
    hModelN,hMiN,hCutN,hImN,hInN,
    b30_logDomain_near hd hDL,
    hConj.eventually (b30_logDomain_near hd hDU)]
    with z hzR hzM hzMi hzCut hzIm hzIn hzDL hzDU

  intro hNotAxis

  have hzSlit : chart (conj z) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hzMi.ne')

  have hzθ : 0 ≤ (chart (conj z)).arg :=
    Complex.arg_nonneg_iff.mpr hzMi.le

  have hzNeg : ¬ (chart (conj z)).arg <
      -(2*Real.pi/3) := by
    intro hn
    linarith only [hn,hzθ,Real.pi_pos]

  have hForwardZ :
      G.F false z=conj (chart (conj z)) :=
    actual_forward_chart_conj_of_common_model_inverse
      CU CL hInv (ball_subset_closedBall hzR) hzM

  have hArgL :
      (G.F false z).arg= -(chart (conj z)).arg := by
    rw [hForwardZ,Complex.arg_conj,
      if_neg (Complex.slitPlane_arg_ne_pi hzSlit)]

  have hNotUpper :
      (chart (conj z)).arg ≠ 2*Real.pi/3 := by
    intro he
    apply hNotAxis
    rw [hArgL,he]

  -- Positive upper model sign excludes exit wedge.

  have hExit :
      ¬ physicalSameRadiusExitWedge chart
        (cartPoint a b) I 1 (2*ε^8) (conj z) := by
    rintro ⟨v,hv,hr,hL,hR⟩
    exact (not_lt_of_ge hzθ)
      (by simpa only [one_mul] using hR)

  have hDec :
      decide (physicalSameRadiusExitWedge chart
        (cartPoint a b) I 1 (2*ε^8) (conj z)) =
          false := by
    simp [hExit]

  have hArgZ :
      (ζ (conj z)).arg=(chart (conj z)).arg :=
    Complex.arg_real_mul _
      (Real.rpow_pos_of_pos hqR _)

  have hPValue (s : Sector)
      (hs : d7CircleTableSector
        (chart (conj z)).arg=s) :
      lowerParametrixReflection PU z=PL s z := by

    have he : PU (conj z)=P s (conj z) := by
      change d7ShiftExit
        (decide (physicalSameRadiusExitWedge
          chart (cartPoint a b) I 1 (2*ε^8)
          (conj z)))
        (d7PhysicalParametrix
          (firstModeOuterUnit a b d χ (conj z))
          (firstModeHalfWeightUnit d (conj z))
          (d7CircleTableSector (chart (conj z)).arg)
          (ζ (conj z)) (chart (conj z)).arg)
        (d7ExitCoefficient
          (firstModePrefactor d (conj z))
          (φ (conj z)) (q:ℝ)) = _
      simp only [hDec,hs,d7ShiftExit,
        Bool.false_eq_true,if_false,P,hArgZ]

    simp only [PL,lowerParametrixReflection,he]

  have hRaw :
      (H z).ofLp =
        S (endpointCircleLensRegion false
          (G.F false z)) z ᵥ*
          (lowerParametrixReflection PU z)⁻¹ := by
    simp only [H,firstModeStoppedH,if_pos hzIn,
      Bool.false_eq_true,if_false,
      WithLp.ofLp_toLp,S,PU,chart,φ]

  have hNoPos :
      ¬ 2*Real.pi/3 < (G.F false z).arg := by
    rw [hArgL]
    intro he
    linarith only [he,hzθ,Real.pi_pos]

  change (H z).ofLp=A z

  by_cases hs : (chart (conj z)).arg < 2*Real.pi/3

  · -- Strict exterior face: literal upperRight.

    have hSec :
        d7CircleTableSector (chart (conj z)).arg =
          .upperRight := by
      simp only [d7CircleTableSector,if_neg hzNeg,
        if_neg (not_lt_of_ge hzθ),if_pos hs]

    have hReg :
        endpointCircleLensRegion false
          (G.F false z)=none := by
      have hh : ¬ (G.F false z).arg <
          -(2*Real.pi/3) := by
        rw [hArgL]
        intro he
        linarith only [he,hs]
      simp only [endpointCircleLensRegion,
        if_neg hNoPos,if_neg hh]

    rw [hRaw,hReg,hPValue _ hSec]

  · -- Strict plus-lens face: literal upperLeft.

    have hgt : 2*Real.pi/3 <
        (chart (conj z)).arg :=
      lt_of_le_of_ne (le_of_not_gt hs)
        hNotUpper.symm

    have hSec :
        d7CircleTableSector (chart (conj z)).arg =
          .upperLeft := by
      simp only [d7CircleTableSector,if_neg hzNeg,
        if_neg (not_lt_of_ge hzθ),if_neg hs]

    have hReg :
        endpointCircleLensRegion false
          (G.F false z)=some true := by
      have hh : (G.F false z).arg <
          -(2*Real.pi/3) := by
        rw [hArgL]
        linarith only [hgt]
      simp [endpointCircleLensRegion,
        hNoPos,hh,endpointLensUpper]

    -- Actual scaled phase on this same point.

    have hBack :
        ZU (chart (conj z))=conj z :=
      CU.left _ (ball_subset_closedBall hzR)
        (ball_subset_closedBall hzM)

    have hφ : φ (conj z) =
        -(4/3:ℂ)*(chart (conj z))^(3/2:ℂ) := by
      simpa only [φ,hBack] using
        hBranch (chart (conj z))
          ⟨ball_subset_closedBall hzM,hzSlit⟩

    have hScale :=
      d7_scaled_polar_three_halves
        (q:ℝ) hqR
        (Complex.slitPlane_ne_zero hzSlit)

    have hzζ : ζ (conj z) ≠ 0 :=
      mul_ne_zero
        (Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos hqR _).ne')
        (Complex.slitPlane_ne_zero hzSlit)

    have hPhase :
        -(4/3:ℂ)*d7PolarPower
          ‖ζ (conj z)‖ (ζ (conj z)).arg (3/2) =
            (q:ℂ)*φ (conj z) := by
      rw [hArgZ]
      change -(4/3:ℂ)*d7PolarPower
        ‖(((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart (conj z)‖
        (chart (conj z)).arg (3/2) = _
      rw [hScale,hφ]
      push_cast <;> ring

    have hRef (s : Sector) :
        PL s z=d7Reflection false (P s (conj z)) := by
      simp [PL,lowerParametrixReflection,
        d7Reflection,d7ReflectionGauge,d7EntryConj]

    have hCancel :
        A z=S (some true) z ᵥ* (PL .upperLeft z)⁻¹ := by
      change S none z ᵥ* (PL .upperRight z)⁻¹ = _
      rw [hRef .upperRight,hRef .upperLeft]
      exact firstMode_reflected_upperOblique_samePoint
        q p a b u h R lam d ε χ c ell z (ζ (conj z))
        HS hd hu hEven hzCut hzIm
        hzDU hzDL hzζ hPhase

    rw [hRaw,hReg,hPValue _ hSec]
    exact hCancel.symm

end
end Nuttall.DeficitII
