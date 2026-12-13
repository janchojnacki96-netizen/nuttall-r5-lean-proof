import Nuttall.DeficitIIFirstModeObliqueFlux
import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitIPhysicalUpperObliqueShiftInactive
import Nuttall.DeficitICauchyActualStoppedHOutwardChart
import Nuttall.DeficitICauchyActualStoppedHOldAiryExit
import Nuttall.DeficitIPhysicalUpperExitHAnalyticBridge

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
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
/-- Literal cancellation of the lower oblique
    at the same physical and model point. -/
theorem firstMode_lowerOblique_samePoint
    (q p : ℕ)
    (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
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
    S (some false) ᵥ* (P .lowerLeft)⁻¹ =
      S none ᵥ* (P .lowerRight)⁻¹ := by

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
  have hf : t^2 = f := firstModeHalfWeight_sq hDom

  have hTail :
      Di * Ray.lowerOblique.jump * D = J :=
    physicalOblique_d7_tail_jump
      false ζ ζ.arg t f φ q ht hf hPhase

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
    simp only [E,D,d7Tail,mul_assoc]

  have hPJ : P .lowerLeft = P .lowerRight * J := by
    rw [hP .lowerLeft,hP .lowerRight,←hTail]
    change E * physicalAiryMatrix ζ
        Ray.lowerOblique.plusSide * D =
      E * physicalAiryMatrix ζ
        Ray.lowerOblique.minusSide * D *
          (Di * Ray.lowerOblique.jump * D)
    rw [physicalAiryMatrix_jump ζ Ray.lowerOblique]
    calc
      _ = E * physicalAiryMatrix ζ
          Ray.lowerOblique.minusSide *
          (D*Di) * Ray.lowerOblique.jump * D := by
            rw [hDD,mul_one]
            simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

  let X (region : Option Bool) : Mat :=
    fun _ j => S region j

  have hK :
      (f*Complex.exp ((q:ℂ)*φ))⁻¹ =
        f⁻¹*Complex.exp (-((q:ℂ)*φ)) := by
    rw [mul_inv_rev,Complex.exp_neg,mul_comm]

  have hX : X (some false) = X none * J := by
    have hJ : J = JumpAlgebra.lower
        (f⁻¹*Complex.exp (-((q:ℂ)*φ))) :=
      congrArg JumpAlgebra.lower hK
    rw [hJ]
    apply Matrix.ext
    intro i j
    fin_cases j <;>
      simp [X,S,f,φ,firstModeLensRow,
        physicalSLensCoefficient,JumpAlgebra.lower,
        Matrix.mul_apply,Fin.sum_univ_two] <;> ring

  obtain ⟨Bm,hBm⟩ :=
    b19_parametrix_isUnit
      (firstModeOuterUnit a b d χ w)
      (firstModeHalfWeightUnit d w)
      .lowerRight hζ

  obtain ⟨Bp,hBp⟩ :=
    b19_parametrix_isUnit
      (firstModeOuterUnit a b d χ w)
      (firstModeHalfWeightUnit d w)
      .lowerLeft hζ

  have hBm' : (Bm : Mat) = P .lowerRight := hBm
  have hBp' : (Bp : Mat) = P .lowerLeft := hBp

  have hBJ : (Bp : Mat) = (Bm : Mat)*J := by
    rw [hBp',hBm']
    exact hPJ

  have H := d7_common_right_jump_cancel
    (X none) (X (some false)) Bm Bp J hX hBJ

  have hMat :
      X (some false) * (P .lowerLeft)⁻¹ =
        X none * (P .lowerRight)⁻¹ := by
    simpa only [Matrix.coe_units_inv,hBm',hBp']
      using H

  funext j
  have hEntry := congrArg (fun M : Mat => M 0 j) hMat
  change (X (some false) * (P .lowerLeft)⁻¹) 0 j =
    (X none * (P .lowerRight)⁻¹) 0 j at hEntry
  simpa only [X,Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum] using hEntry

/-- Only geometric regular-point conditions.
    Chart admission and shift inactivity are
    derived below. -/
def B20LowerObliquePoint
    (G : D10ActualStoppedContour)
    (a b : ℝ) (χ : ℝ → ℝ) (w : ℂ) : Prop :=
  ‖w-(G.E true).chart.tip‖ < (G.E true).ρ ∧
  (G.E false).ρ < ‖w-(G.E false).chart.tip‖ ∧
  w ∉ range (physicalMomentPoint a b χ) ∧
  w.im ≠ 0 ∧
  (G.F true w).arg = -(2*Real.pi/3)

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- B20: literal analytic continuation through
    the lower oblique of the upper stopped disk.

    Outputs ordinary banks directly in B19c's
    existing interface. -/
theorem firstMode_lowerOblique_analytic_and_banks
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
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
    (hBranch :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε (Z l)
          (curvedRoot a b χ (Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ)) :
    let H := firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c ell
    (∀ w, B20LowerObliquePoint G a b χ w →
      ∀ j : Fin 2,
        AnalyticAt ℂ (fun z => (H z).ofLp j) w) ∧
    (∀ (n : ℕ) (X : Fin (n+2) → ℝ → ℝ)
        (i : Fin n) (α β : ℝ) (j : Fin 2),
      (∀ y ∈ Icc α β,
        B20LowerObliquePoint G a b χ
          (cartPoint (X i.castSucc.succ y) y)) →
      B19cCommonBanks
        (fun z => (H z).ofLp j) X i α β) := by

  classical
  intro H

  have hAt (w : ℂ)
      (hPoint : B20LowerObliquePoint G a b χ w)
      (j : Fin 2) :
      AnalyticAt ℂ (fun z => (H z).ofLp j) w := by

    obtain ⟨hIn,hOther,hSrc,hIm,hAngle⟩ := hPoint

    let A := cartPoint a b
    let chart := G.F true
    let φ := fun z : ℂ =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    have hρ : 0 < ε^8 := by
      rw [←hRad true]
      exact (G.E true).ρ_pos

    have hb := HS.graph.height_pos

    have hEnds : χ (-b)=a ∧ χ b=a :=
      ⟨HS.graph.left_end,HS.graph.right_end⟩

    have hCut : w ∉ curvedCut b χ := by
      intro hz
      apply hSrc
      rw [physicalMomentPoint_range_eq hEnds]
      exact Or.inl hz

    have hTipK : A ∈ curvedCut b χ := by
      change A.im ∈ Icc (-b) b ∧ A.re=χ A.im
      simp only [A,cartPoint_re,cartPoint_im,hEnds.2]
      exact ⟨⟨by linarith only [hb],le_rfl⟩,True.intro⟩

    have hDomain (z : ℂ)
        (hz : ‖z-(G.E true).chart.tip‖ <
          (G.E true).ρ) :
        z ∈ firstModeLogDomain d := by
      apply HS.tube_subset
      change infDist z (curvedCut b χ) < r
      have hz' : ‖z-A‖ < ε^8 := by
        simpa only [A,hTip,hRad] using hz
      have hN := infDist_le_dist_of_mem (x:=z) hTipK
      rw [dist_eq_norm] at hN
      exact (hN.trans_lt hz').trans_le hTube

    have hInner : ‖w-A‖ < ε^8 := by
      simpa only [A,hTip,hRad] using hIn

    have hw : w ∈ ball A G.Q.R := by
      rw [mem_ball,dist_eq_norm]
      linarith only [hInner,hρ,hρR]

    have hModel : chart w ∈ ball (0:ℂ) G.Q.S := by
      rw [mem_ball,dist_zero_right]
      have hN := C.forward_norm_le_dist_tip
        (ball_subset_closedBall hw)
      exact hN.trans_lt
        ((mul_lt_mul_of_pos_left
          (show ‖w-A‖ < 2*ε^8 by
            linarith only [hInner,hρ])
          G.Q.U_pos).trans_le hρS)

    have hChart : AnalyticAt ℂ chart w := by
      have hD : DifferentiableOn ℂ chart
          (ball A G.Q.R) :=
        fun z hz => (C.forward z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
      exact hD.analyticOnNhd isOpen_ball w hw

    have hθ : (chart w).arg < 0 := by
      change (G.F true w).arg < 0
      rw [hAngle]
      linarith only [Real.pi_pos]

    have hMi : (chart w).im < 0 :=
      Complex.arg_neg_iff.mp hθ

    have hSlit : chart w ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr hMi.ne)

    have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

    let ζ (z : ℂ) :=
      (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z

    let N := firstModeOuterUnit a b d χ
    let F := firstModeHalfWeightUnit d

    let P (s : Sector) (z : ℂ) :=
      d7PhysicalParametrix (N z) (F z)
        s (ζ z) (ζ z).arg

    let S := fun region =>
      firstModeLensRow region
        q p a b u h R lam d ε χ c ell

    let J := fun z : ℂ =>
      S none z ᵥ* (P .lowerRight z)⁻¹

    -- Fixed lowerRight analytic germ.

    have hζ : AnalyticAt ℂ ζ w :=
      analyticAt_const.mul hChart

    have hζMi : (ζ w).im < 0 := by
      simpa [ζ,Complex.mul_im] using
        mul_neg_of_pos_of_neg
          (Real.rpow_pos_of_pos hqR (2/3:ℝ)) hMi

    have hζSlit : ζ w ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr hζMi.ne)

    let t := fun z : ℂ =>
      Complex.exp (firstModeLog d z/2)

    have ht : AnalyticAt ℂ t w :=
      ((firstModeLog_analyticOnNhd hd w
        (hDomain w hIn)).div_const (c:=(2:ℂ))).cexp'

    have hN := b19_outer_entries HS hCut

    have hF (i k : Fin 2) :
        AnalyticAt ℂ
          (fun z => (↑(F z):Mat) i k) w :=
      (b19_weight_entries ht
        (Complex.exp_ne_zero _) i k).1

    have hFi (i k : Fin 2) :
        AnalyticAt ℂ
          (fun z => (↑(F z)⁻¹:Mat) i k) w :=
      (b19_weight_entries ht
        (Complex.exp_ne_zero _) i k).2

    have hB (i k : Fin 2) :
        AnalyticAt ℂ
          (fun z => d7B0Inverse
            (ζ z) (ζ z).arg i k) w :=
      (physical_Airy_inverse_factors_analyticAt_principal
        hζSlit i k).1.comp hζ

    have hT (i k : Fin 2) :
        AnalyticAt ℂ
          (fun z => d7RightInverse
            (ζ z) (ζ z).arg i k) w :=
      (physical_Airy_inverse_factors_analyticAt_principal
        hζSlit i k).2.comp hζ

    have hAiry (i k : Fin 2) :
        AnalyticAt ℂ
          (fun z => physicalAiryMatrix
            (ζ z) .lowerRight i k) w :=
      (physical_Airy_fixed_sector_matrix_entry_analyticAt
        .lowerRight (ζ w) i k).comp hζ

    have hP (i k : Fin 2) :
        AnalyticAt ℂ
          (fun z => P .lowerRight z i k) w := by
      unfold P d7PhysicalParametrix
      exact b19_mul_entries
        (b19_mul_entries
          (b19_mul_entries
            (b19_mul_entries
              (b19_mul_entries hN hF) hB)
                hAiry) hT) hFi i k

    have hUnit : IsUnit (P .lowerRight w) :=
      b19_parametrix_isUnit (N w) (F w)
        .lowerRight (Complex.slitPlane_ne_zero hζSlit)

    have hInv :=
      upper_nonsingular_matrix_inverse_entry_analyticAt
        hP
        ((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero

    -- Reuse green B18b instead of repeating
    -- the Y2 and normalized-row calculation.

    have hS (k : Fin 2) :
        AnalyticAt ℂ (fun z => S none z k) w :=
      firstMode_fixed_lensRow_analyticAt
        (q:=q) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
        HS hd hu c ell none hI hSrc hIm
        (Or.inl rfl) k

    have hJ : AnalyticAt ℂ (fun z => J z j) w := by
      simp only [J,Matrix.vecMul,dotProduct,
        Fin.sum_univ_two]
      exact ((hS 0).mul (hInv 0 j)).add
        ((hS 1).mul (hInv 1 j))

    -- Genuine vertical reference stays in
    -- the right model half-plane.

    have hRef (s : ℝ) (hs : s ∈ Ioo 0 (2*ε^8)) :
        0 < (chart (A+s•I)).re := by
      let v := A+s•I

      have hvNorm : ‖v-A‖=s := by
        simp [v,Complex.real_smul,norm_mul,
          Complex.norm_I,Complex.norm_real,
          Real.norm_eq_abs,abs_of_pos hs.1]

      have hvR : v ∈ closedBall A G.Q.R := by
        rw [mem_closedBall,dist_eq_norm,hvNorm]
        exact hs.2.le.trans hρR

      have hvS : chart v ∈ closedBall (0:ℂ) G.Q.S := by
        rw [mem_closedBall,dist_zero_right]
        have hN := C.forward_norm_le_dist_tip hvR
        rw [hvNorm] at hN
        exact hN.trans
          ((mul_le_mul_of_nonneg_left hs.2.le
            G.Q.U_pos.le).trans hρS)

      have C' : Chart G.Q A chart F₁ F₂ Z Z₁
          (sideSign true) := C

      exact (C'.outward_vertical_forward_re
        (tip:=true) hs.1
        (by simp [v,Complex.real_smul,sideSign])
        hvR hvS).2

    have hInactive :=
      hChart.continuousAt.tendsto.eventually
        (physical_upper_oblique_shift_inactive_eventually
          hSlit false (by simpa using hAngle))

    have hArg :=
      (Complex.continuousAt_arg hSlit).comp
        hChart.continuousAt

    have hNegN : ∀ᶠ z in 𝓝 w, (chart z).arg < 0 :=
      hArg.tendsto.eventually (Iio_mem_nhds hθ)

    have hSlitN : ∀ᶠ z in 𝓝 w, chart z ∈ slitPlane :=
      hChart.continuousAt.tendsto.eventually
        (isOpen_slitPlane.mem_nhds hSlit)

    have hModelN : ∀ᶠ z in 𝓝 w,
        chart z ∈ ball (0:ℂ) G.Q.S :=
      hChart.continuousAt.tendsto.eventually
        (isOpen_ball.mem_nhds hModel)

    have hInN : ∀ᶠ z in 𝓝 w,
        ‖z-(G.E true).chart.tip‖ < (G.E true).ρ :=
      ((show Continuous (fun z : ℂ =>
        ‖z-(G.E true).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually
          (Iio_mem_nhds hIn)

    have hOtherN : ∀ᶠ z in 𝓝 w,
        (G.E false).ρ < ‖z-(G.E false).chart.tip‖ :=
      ((show Continuous (fun z : ℂ =>
        ‖z-(G.E false).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually
          (Ioi_mem_nhds hOther)

    apply hJ.congr

    filter_upwards [
      hInactive,hNegN,hSlitN,hModelN,
      hInN,hOtherN,isOpen_ball.mem_nhds hw]
      with z hInactiveZ hzNeg hzSlit
        hzModel hzIn hzOther hzR

    have hW : ¬ physicalSameRadiusExitWedge
        chart A I 1 (2*ε^8) z := by
      rintro ⟨s,hs,hr,hL,hU⟩
      exact hInactiveZ _ (hRef s hs)
        ⟨by simpa only [one_mul] using hL,
         by simpa only [one_mul] using hU⟩

    have hDec : decide (physicalSameRadiusExitWedge
        chart A I 1 (2*ε^8) z) = false := by
      simp [hW]

    have hArgZ : (ζ z).arg = (chart z).arg :=
      Complex.arg_real_mul _
        (Real.rpow_pos_of_pos hqR _)

    have hBack : Z (chart z)=z :=
      C.left z (ball_subset_closedBall hzR)
        (ball_subset_closedBall hzModel)

    have hφ : φ z = -(4/3:ℂ)*(chart z)^(3/2:ℂ) := by
      simpa only [φ,hBack] using
        hBranch (chart z)
          ⟨ball_subset_closedBall hzModel,hzSlit⟩

    have hScale := d7_scaled_polar_three_halves
      (q:ℝ) hqR (Complex.slitPlane_ne_zero hzSlit)

    have hPhase :
        -(4/3:ℂ)*d7PolarPower
          ‖ζ z‖ (ζ z).arg (3/2) = (q:ℂ)*φ z := by
      rw [hArgZ]
      change -(4/3:ℂ)*d7PolarPower
        ‖(((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z‖
        (chart z).arg (3/2) = _
      rw [hScale,hφ]
      push_cast <;> ring

    have hzζ : ζ z ≠ 0 :=
      mul_ne_zero
        (Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos hqR _).ne')
        (Complex.slitPlane_ne_zero hzSlit)

    have hCancel :
        S (some false) z ᵥ* (P .lowerLeft z)⁻¹ =
          J z :=
      firstMode_lowerOblique_samePoint
        q p a b u h R lam d ε χ c ell z (ζ z)
        (hDomain z hzIn) hzζ hPhase

    have hPValue (s : Sector)
        (hs : d7CircleTableSector (chart z).arg=s) :
        firstModeUpperCircleValue
          (q:ℝ) (ε^8) a b d χ chart φ z=P s z := by
      change d7ShiftExit
        (decide (physicalSameRadiusExitWedge
          chart A I 1 (2*ε^8) z))
        (d7PhysicalParametrix (N z) (F z)
          (d7CircleTableSector (chart z).arg)
          (ζ z) (chart z).arg)
        (d7ExitCoefficient
          (firstModePrefactor d z) (φ z) (q:ℝ)) = _
      simp only [hDec,hs,d7ShiftExit,
        Bool.false_eq_true,if_false,P,hArgZ]

    have hRaw :
        (H z).ofLp =
          S (endpointCircleLensRegion true (chart z)) z ᵥ*
            (firstModeUpperCircleValue
              (q:ℝ) (ε^8) a b d χ chart φ z)⁻¹ := by
      simp only [H,firstModeStoppedH,
        if_neg (not_lt_of_ge hzOther.le),
        if_pos hzIn,if_true,
        WithLp.ofLp_toLp,S,chart,φ]

    have hUpper : ¬ 2*Real.pi/3 < (chart z).arg := by
      linarith only [hzNeg,Real.pi_pos]

    have hEq : (H z).ofLp = J z := by

      by_cases hs : (chart z).arg < -(2*Real.pi/3)

      · have hSec :
            d7CircleTableSector (chart z).arg =
              .lowerLeft := by
          simp only [d7CircleTableSector,if_pos hs]

        have hReg :
            endpointCircleLensRegion true (chart z) =
              some false := by
          simp [endpointCircleLensRegion,hUpper,hs,
            endpointLensUpper,Bool.xor]

        rw [hRaw,hReg,hPValue _ hSec]
        exact hCancel

      · -- Includes equality on the ray itself.

        have hSec :
            d7CircleTableSector (chart z).arg =
              .lowerRight := by
          simp only [d7CircleTableSector,
            if_neg hs,if_pos hzNeg]

        have hReg :
            endpointCircleLensRegion true (chart z) =
              none := by
          simp only [endpointCircleLensRegion,
            if_neg hUpper,if_neg hs]

        rw [hRaw,hReg,hPValue _ hSec]


    exact (congrFun hEq j).symm

  -- Existing B19c interface: no new flux sum.
  -- Both limits now follow from proved
  -- analyticity of the literal representative.

  refine ⟨hAt,?_⟩

  intro n X i α β j hPoints
  intro y hy

  let w := cartPoint (X i.castSucc.succ y) y

  have hC :=
    (hAt w (hPoints y hy) j).continuousAt

  exact ⟨(H w).ofLp j,
    hC.tendsto.mono_left nhdsWithin_le_nhds,
    hC.tendsto.mono_left nhdsWithin_le_nhds⟩

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.firstMode_lowerOblique_samePoint

#print axioms Nuttall.DeficitII.firstMode_lowerOblique_analytic_and_banks
