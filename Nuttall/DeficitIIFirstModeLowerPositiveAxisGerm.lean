import Nuttall.DeficitIIFirstModePositiveAxisGerm
import Nuttall.DeficitIPhysicalCanonicalInverseReflectionCommonBall
import Nuttall.DeficitIAnalyticConjReflection
import Nuttall.DeficitIAiryLowerReflection
import Nuttall.DeficitIPhysicalUpperExitHAnalyticBridge
import Nuttall.DeficitIActualModelHorizontalAfterStopHeight

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix ComplexConjugate BigOperators

noncomputable section

set_option autoImplicit false

/-- Reflect ONLY the actual parametrix germ.
    Its unit and inverse retain the same
    restored-label reflection convention. -/
theorem b22_reflected_P_analytic_unit
    (P : ℂ → Mat) {w : ℂ}
    (hP : ∀ i j : Fin 2,
      AnalyticAt ℂ (fun z => P z i j) (conj w))
    (hU : IsUnit (P (conj w))) :
    let PL := lowerParametrixReflection P
    (∀ i j : Fin 2,
      AnalyticAt ℂ (fun z => PL z i j) w) ∧
    IsUnit (PL w) := by

  intro PL

  constructor

  · intro i j
    obtain ⟨r, hr, hball⟩ :=
      (hP i j).exists_ball_analyticOnNhd

    have H :=
      analyticOnNhd_conj_reflected
        (V:=ball (conj w) r)
        isOpen_ball hball

    exact H w (mem_ball_self hr)

  · obtain ⟨U,hU⟩ := hU

    refine ⟨d7ReflectionUnit false U,?_⟩

    rw [d7ReflectionUnit_val,hU]

    simp [PL,lowerParametrixReflection,
      d7Reflection,d7ReflectionGauge,d7EntryConj]

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first reflected regular seam: the positive
    model axis in the actual LOWER stopped disk.

    No reflection of c, ell or the original
    physical S row is used. -/
theorem firstModeStoppedH_lower_positive_axis_analyticAt
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r
      dloU dhiU dloL dhiL μ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {Lu Ll FU₁ FU₂ FL₁ FL₂ : ℂ → ℂ}

    (DU : PhysicalEndpointInverseCertificate
      (cartPoint a b) Lu G.Q.R G.Q.S
      dloU dhiU G.Q.K)

    (DL : PhysicalEndpointInverseCertificate
      (cartPoint a (-b)) Ll G.Q.R G.Q.S
      dloL dhiL G.Q.K)

    (CU : Chart G.Q (cartPoint a b)
      (G.F true) FU₁ FU₂ DU.Z DU.Z₁ 1)

    (CL : Chart G.Q (cartPoint a (-b))
      (G.F false) FL₁ FL₂ DL.Z DL.Z₁ (-1))

    (hInvNear : ∀ᶠ l in 𝓝 (0:ℂ),
      DL.Z (conj l)=conj (DU.Z l))

    (c : Fin p → ℂ) (ell : ℂ)

    (hq : 0 < q) (hd : 0 < d) (hu : 0 < u)

    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)

    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))

    (hTip : (G.E false).chart.tip =
      cartPoint a (-b))

    (hRad : ∀ tip : Bool, (G.E tip).ρ=ε^8)
    (hTube : ε^8 ≤ r)
    (hdhi : 0 < dhiU)
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
    (hSmall : G.Q.K*(2*ε^8) ≤ G.Q.V⁻¹/8)
    (hμ : 0 < μ)
    (hAxis : μ*‖DU.Z₁ 0‖ ≤ (-DU.Z₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8) < μ/G.Q.V)

    (hBranch :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε (DU.Z l)
          (curvedRoot a b χ (DU.Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ))

    {t : ℝ} (ht : 0 < t) (htS : t < G.Q.S)
    (j : Fin 2) :

    let w := DL.Z (t:ℂ)

    ‖w-(G.E false).chart.tip‖ < (G.E false).ρ →

    w ∉ range (physicalMomentPoint a b χ) →

    AnalyticAt ℂ
      (fun z => (firstModeStoppedH
        G q p a b u h R lam d ε (ε^8)
        χ c ell z).ofLp j) w := by

  classical
  intro w hIn hSrc

  let v := DU.Z (t:ℂ)
  let chart := G.F true

  let φ := fun z : ℂ =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  let PU := firstModeUpperCircleValue
    (q:ℝ) (ε^8) a b d χ chart φ

  have hb := HS.graph.height_pos
  have hSpos : 0 < G.Q.S := ht.trans htS

  -- Pair the two genuine inverse charts.

  have hParam : (t:ℂ) ∈ ball (0:ℂ) G.Q.S := by
    rw [mem_ball,dist_zero_right,
      Complex.norm_of_nonneg ht.le]
    exact htS

  have hPC := ball_subset_closedBall hParam

  have hInv :=
    physicalEndpointInverse_reflection_on_common_ball
      DU DL hSpos hInvNear

  have hW : w=conj v := by
    simpa only [w,v,Complex.conj_ofReal]
      using hInv (t:ℂ) hParam

  have hPair : conj w=v := by
    rw [hW,Complex.conj_conj]

  have hv : v ∈ ball (cartPoint a b) G.Q.R :=
    (DU.right _ hPC).1

  have hw : w ∈ ball (cartPoint a (-b)) G.Q.R :=
    (DL.right _ hPC).1

  have hFU : chart v=(t:ℂ) :=
    CU.right _ hPC

  have hFL : G.F false w=(t:ℂ) :=
    CL.right _ hPC

  have hPos : 0 < (chart v).re := by
    simpa only [hFU,Complex.ofReal_re] using ht

  have hOld : (chart v).arg=0 := by
    apply Complex.arg_eq_zero_iff.mpr
    exact ⟨hPos.le,by rw [hFU]; exact Complex.ofReal_im _⟩

  have hModel : chart v ∈ ball (0:ℂ) G.Q.S :=
    hFU.symm ▸ hParam

  have hConjTip :
      cartPoint a (-b)=conj (cartPoint a b) := by
    apply Complex.ext <;>
      simp [cartPoint_re,cartPoint_im,
        Complex.conj_re,Complex.conj_im]

  have hDist :
      ‖v-cartPoint a b‖ =
        ‖w-(G.E false).chart.tip‖ := by
    rw [hTip,hW,hConjTip,←map_sub,Complex.norm_conj]

  have hDisk : ‖v-cartPoint a b‖ < ε^8 := by
    rw [hDist,←hRad false]
    exact hIn

  -- The positive-model point lies beyond the tip.

  have hVim : b < v.im := by
    have H :=
      CU.model_horizontal_signed_height_lt
        (mem_closedBall_self hSpos.le)
        hPC (by simp)
        (show (0:ℂ).re < (t:ℂ).re by simpa using ht)

    simpa only [CU.zero,cartPoint_im,one_mul,v]
      using H

  have hIm : w.im ≠ 0 := by
    rw [hW,Complex.conj_im,neg_ne_zero]
    exact (hb.trans hVim).ne'

  have hCut : v ∉ curvedCut b χ :=
    fun H => (not_le_of_gt hVim) H.1.2

  have hInner : 0 < ‖v-cartPoint a b‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hv' := sub_eq_zero.mp he
    rw [hv',cartPoint_im] at hVim
    exact (lt_irrefl _) hVim

  have hTipK : cartPoint a b ∈ curvedCut b χ := by
    refine ⟨?_,?_⟩
    · rw [cartPoint_im]
      exact ⟨by linarith only [hb],le_rfl⟩
    · simp [cartPoint_re,cartPoint_im,
        HS.graph.right_end]

  -- Signed first-mode domain on the upper germ.
  -- No positive-a guard is imposed.

  have hDiskN : ∀ᶠ z in 𝓝 v,
      ‖z-cartPoint a b‖ < ε^8 :=
    ((show Continuous (fun z : ℂ =>
      ‖z-cartPoint a b‖) by fun_prop).continuousAt.tendsto).eventually
        (Iio_mem_nhds hDisk)

  have hDomN : ∀ᶠ z in 𝓝 v,
      z ∈ firstModeLogDomain d := by
    filter_upwards [hDiskN] with z hz
    apply HS.tube_subset
    change infDist z (curvedCut b χ) < r
    have H := infDist_le_dist_of_mem (x:=z) hTipK
    rw [dist_eq_norm] at H
    exact (H.trans_lt hz).trans_le hTube

  have hDom := hDomN.self_of_nhds

  have hTrueNeg (s : ℝ)
      (hs : s ∈ Ioo 0 (2*ε^8))
      (_ : ‖chart (cartPoint a b+s•I)‖=‖chart v‖) :
      (chart (cartPoint a b+s•I)).arg < 0 := by

    apply Complex.arg_neg_iff.mpr

    have H := CU.outward_vertical_signed_im_negative
      (ρ:=ε^8) hμ hAxis hρR hAngle hs

    simpa only [chart,one_mul,Complex.real_smul]
      using H

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  -- B21 is used on the actual reflected point.

  have hNear :=
    firstModeUpperCircleValue_eventually_eq_upperRightAtOldExit
      (d:=d) (χ:=χ) (φ:=φ) G.Q DU CU
      hqR hdhi hInner hDisk hρR hρS hSmall
      hOld hModel hPos hTrueNeg hBranch hDomN

  -- Fixed upperRight analytic parametrix.
  -- Reuse the exported B19a producers.

  have hChart : AnalyticAt ℂ chart v := by
    have H : DifferentiableOn ℂ chart
        (ball (cartPoint a b) G.Q.R) :=
      fun z hz => (CU.forward z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
    exact H.analyticOnNhd isOpen_ball v hv

  let ζ (z : ℂ) :=
    (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z

  let N := firstModeOuterUnit a b d χ
  let Fh := firstModeHalfWeightUnit d

  let base (z : ℂ) :=
    d7PhysicalParametrix (N z) (Fh z)
      .upperRight (ζ z) (ζ z).arg

  have hζ : AnalyticAt ℂ ζ v :=
    analyticAt_const.mul hChart

  have hζPos : 0 < (ζ v).re := by
    simpa [ζ,Complex.mul_re] using
      mul_pos (Real.rpow_pos_of_pos hqR (2/3:ℝ)) hPos

  have hζSlit : ζ v ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hζPos)

  let fhalf := fun z : ℂ =>
    Complex.exp (firstModeLog d z/2)

  have hfhalf : AnalyticAt ℂ fhalf v :=
    ((firstModeLog_analyticOnNhd hd v hDom).div_const
      (c:=(2:ℂ))).cexp'

  have hF (i k : Fin 2) :
      AnalyticAt ℂ (fun z => (↑(Fh z):Mat) i k) v :=
    (b19_weight_entries hfhalf
      (Complex.exp_ne_zero _) i k).1

  have hFi (i k : Fin 2) :
      AnalyticAt ℂ (fun z => (↑(Fh z)⁻¹:Mat) i k) v :=
    (b19_weight_entries hfhalf
      (Complex.exp_ne_zero _) i k).2

  have hN := b19_outer_entries HS hCut

  have hB (i k : Fin 2) :
      AnalyticAt ℂ
        (fun z => d7B0Inverse (ζ z) (ζ z).arg i k) v :=
    (physical_Airy_inverse_factors_analyticAt_principal
      hζSlit i k).1.comp hζ

  have hT (i k : Fin 2) :
      AnalyticAt ℂ
        (fun z => d7RightInverse (ζ z) (ζ z).arg i k) v :=
    (physical_Airy_inverse_factors_analyticAt_principal
      hζSlit i k).2.comp hζ

  have hA (i k : Fin 2) :
      AnalyticAt ℂ
        (fun z => physicalAiryMatrix
          (ζ z) .upperRight i k) v :=
    (physical_Airy_fixed_sector_matrix_entry_analyticAt
      .upperRight (ζ v) i k).comp hζ

  have hBase (i k : Fin 2) :
      AnalyticAt ℂ (fun z => base z i k) v := by
    unfold base d7PhysicalParametrix
    exact b19_mul_entries
      (b19_mul_entries
        (b19_mul_entries
          (b19_mul_entries
            (b19_mul_entries hN hF) hB) hA) hT)
      hFi i k

  have hUnit : IsUnit (base v) :=
    b19_parametrix_isUnit
      (N v) (Fh v) .upperRight
      (Complex.slitPlane_ne_zero hζSlit)

  have hNear' : PU =ᶠ[𝓝 v] base := by
    filter_upwards [hNear] with z hz
    have hArgZ : (ζ z).arg=(chart z).arg :=
      Complex.arg_real_mul _
        (Real.rpow_pos_of_pos hqR _)
    simpa only [PU,base,N,Fh,ζ,hArgZ] using hz

  -- Transport this exact analytic unit, not H.

  let PL := lowerParametrixReflection base

  have hBase' (i k : Fin 2) :
      AnalyticAt ℂ
        (fun z => base z i k) (conj w) := by
    rw [hPair]
    exact hBase i k

  have hUnit' : IsUnit (base (conj w)) := by
    rw [hPair]
    exact hUnit

  obtain ⟨hPL,hUL⟩ :=
    b22_reflected_P_analytic_unit base hBase' hUnit'

  have hInvL :=
    upper_nonsingular_matrix_inverse_entry_analyticAt
      hPL
      ((Matrix.isUnit_iff_isUnit_det _).1 hUL).ne_zero

  have hConj : Tendsto (conj : ℂ→ℂ)
      (𝓝 w) (𝓝 v) := by
    rw [←hPair]
    exact Complex.continuous_conj.tendsto w

  have hLiteral :
      lowerParametrixReflection PU =ᶠ[𝓝 w] PL := by
    filter_upwards [hConj.eventually hNear'] with z hz
    simp only [PL,lowerParametrixReflection,hz]

  -- The original lower S uses EXACTLY c and ell.

  let S := firstModeLensRow none
    q p a b u h R lam d ε χ c ell

  have hS (k : Fin 2) :
      AnalyticAt ℂ (fun z => S z k) w :=
    firstMode_fixed_lensRow_analyticAt
      (q:=q) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      HS hd hu c ell none hI hSrc hIm
      (Or.inl rfl) k

  have hRow :
      AnalyticAt ℂ
        (fun z => (S z ᵥ* (PL z)⁻¹) j) w := by
    simp only [Matrix.vecMul,dotProduct,
      Fin.sum_univ_two]
    exact ((hS 0).mul (hInvL 0 j)).add
      ((hS 1).mul (hInvL 1 j))

  -- Literal lower disk and lens selectors.

  have hCF :=
    (CL.forward w (ball_subset_closedBall hw)).1.continuousAt

  have hReL : 0 < (G.F false w).re := by
    simpa only [hFL,Complex.ofReal_re] using ht

  have hReN : ∀ᶠ z in 𝓝 w,
      0 < (G.F false z).re :=
    (Complex.continuous_re.continuousAt.comp hCF).tendsto.eventually
      (Ioi_mem_nhds hReL)

  have hInN : ∀ᶠ z in 𝓝 w,
      ‖z-(G.E false).chart.tip‖ < (G.E false).ρ :=
    ((show Continuous (fun z : ℂ =>
      ‖z-(G.E false).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually
        (Iio_mem_nhds hIn)

  apply hRow.congr

  filter_upwards [hLiteral,hReN,hInN]
    with z hzP hzRe hzIn

  have hArg := abs_lt.mp
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hzRe))

  have hLo : -(2*Real.pi/3) < (G.F false z).arg := by
    linarith only [hArg.1,Real.pi_pos]

  have hHi : (G.F false z).arg < 2*Real.pi/3 := by
    linarith only [hArg.2,Real.pi_pos]

  have hReg :
      endpointCircleLensRegion false (G.F false z)=none := by
    simp only [endpointCircleLensRegion,
      if_neg (not_lt_of_ge hHi.le),
      if_neg (not_lt_of_ge hLo.le)]

  simp only [firstModeStoppedH,if_pos hzIn,
    Bool.false_eq_true,if_false,WithLp.ofLp_toLp]

  change (S z ᵥ* (PL z)⁻¹) j =
    (firstModeLensRow
      (endpointCircleLensRegion false (G.F false z))
      q p a b u h R lam d ε χ c ell z
      ᵥ* (lowerParametrixReflection PU z)⁻¹) j

  rw [hReg,hzP]

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.b22_reflected_P_analytic_unit

#print axioms Nuttall.DeficitII.firstModeStoppedH_lower_positive_axis_analyticAt
