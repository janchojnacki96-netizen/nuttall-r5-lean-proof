import Nuttall.DeficitIIFirstModeUpperRightAiryAnalytic
import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitICauchyActualStoppedHOldAiryExit
import Nuttall.DeficitICauchyActualChartOutwardAngle
import Nuttall.DeficitIPhysicalUpperExitHAnalyticBridge

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix BigOperators

noncomputable section

set_option autoImplicit false

private def b21Core
    (s : Sector) (ζ : ℂ) (θ : ℝ) : Mat :=
  d7B0Inverse ζ θ *
    physicalAiryMatrix ζ s *
    d7RightInverse ζ θ

private theorem b21_unshifted
    (N F : Matˣ) (s : Sector) (ζ : ℂ) (θ : ℝ) :
    d7PhysicalParametrix N F s ζ θ =
      (↑(N*F) : Mat) * b21Core s ζ θ *
        (↑F⁻¹ : Mat) := by
  simp only [d7PhysicalParametrix, b21Core,
    Units.val_mul, mul_assoc]

/-- The exit shift has a weight-independent core. -/
private theorem b21_shift_core
    (N F : Matˣ) (s : Sector) (ζ : ℂ) (θ : ℝ)
    (inside : Bool) (t f v : ℂ)
    (ht : t ≠ 0) (hf : t^2 = f)
    (hFi : (↑F⁻¹ : Mat) = d7WeightInverse t) :
    d7ShiftExit inside
      (d7PhysicalParametrix N F s ζ θ) (f*v) =
      (↑(N*F) : Mat) *
        d7ShiftExit inside (b21Core s ζ θ) v *
        (↑F⁻¹ : Mat) := by

  cases inside
  · exact b21_unshifted N F s ζ θ
  · have hJ :
        (↑F⁻¹ : Mat)*d7ExitShear (f*v) =
          d7ExitShear v*(↑F⁻¹ : Mat) := by
      rw [hFi, ← hf]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [d7WeightInverse, d7ExitShear,
          Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [ht] <;> ring

    change
      d7PhysicalParametrix N F s ζ θ *
        d7ExitShear (f*v) =
      (↑(N*F) : Mat) *
        (b21Core s ζ θ*d7ExitShear v) *
        (↑F⁻¹ : Mat)

    rw [b21_unshifted N F s ζ θ]

    calc
      _ = (↑(N*F) : Mat)*b21Core s ζ θ *
          ((↑F⁻¹ : Mat)*d7ExitShear (f*v)) := by
            simp only [mul_assoc]
      _ = _ := by
        rw [hJ]
        simp only [mul_assoc]

private theorem b21_core_cancel
    (K F : Matˣ) (A B : Mat)
    (h : (K:Mat)*A*(↑F⁻¹:Mat) =
      (K:Mat)*B*(↑F⁻¹:Mat)) :
    A=B := by

  have h₁ := congrArg (fun M : Mat => M*(F:Mat)) h

  have h₂ : (K:Mat)*A = (K:Mat)*B := by
    simpa only [mul_assoc, Units.inv_mul, mul_one]
      using h₁

  have h₃ :=
    congrArg (fun M : Mat => (↑K⁻¹:Mat)*M) h₂

  simpa only [← mul_assoc, Units.inv_mul, one_mul]
    using h₃

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport the verified Part I old-exit germ
    to the literal first-mode weight.

    No analyticity or domain guard for the old
    Mellin weight is required. -/
theorem firstModeUpperCircleValue_eventually_eq_upperRightAtOldExit
    {q ρ a b d dlo dhi : ℝ}
    {χ : ℝ → ℝ}
    {Lc F F₁ F₂ φ : ℂ → ℂ}
    {w : ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate
      (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b)
      F F₁ F₂ D.Z D.Z₁ 1)
    (hq : 0 < q)
    (hdhi : 0 < dhi)
    (hInner : 0 < ‖w-cartPoint a b‖)
    (hDisk : ‖w-cartPoint a b‖ < ρ)
    (hρR : 2*ρ ≤ Q.R)
    (hρS : Q.U*(2*ρ) ≤ Q.S)
    (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8)
    (hOld : (F w).arg=0)
    (hModel : F w ∈ ball (0:ℂ) Q.S)
    (hPos : 0 < (F w).re)
    (hTrueNeg : ∀ s ∈ Ioo 0 (2*ρ),
      ‖F (cartPoint a b+s•I)‖=‖F w‖ →
        (F (cartPoint a b+s•I)).arg < 0)
    (hBranch :
      ∀ l ∈ closedBall (0:ℂ) Q.S ∩ slitPlane,
        φ (D.Z l) = -(4/3:ℂ)*l^(3/2:ℂ))
    (hDom : ∀ᶠ z in 𝓝 w,
      z ∈ firstModeLogDomain d) :
    firstModeUpperCircleValue q ρ a b d χ F φ
      =ᶠ[𝓝 w]
      (fun z =>
        d7PhysicalParametrix
          (firstModeOuterUnit a b d χ z)
          (firstModeHalfWeightUnit d z)
          .upperRight
          (((q^(2/3:ℝ):ℝ):ℂ)*F z)
          (F z).arg) := by

  classical

  have hOldG :=
    actualD7UpperCircleValue_eventually_eq_upperRightAtOldExit
      (d:=d) (χ:=χ) Q D C
      hq hdhi hInner hDisk hρR hρS hSmall
      hOld hModel hPos hTrueNeg hBranch

  filter_upwards [hOldG,hDom] with z hz hdz

  let ζ := (((q^(2/3:ℝ):ℝ):ℂ)*F z)
  let θ := (F z).arg
  let s := d7CircleTableSector θ

  let inside := decide
    (physicalSameRadiusExitWedge
      F (cartPoint a b) I 1 (2*ρ) z)

  let v := Complex.exp ((q:ℂ)*φ z)

  let N₀ := actualD7OuterUnit a b d χ (deriv χ) z
  let F₀ := actualD7HalfWeightUnit d z

  let N₁ := firstModeOuterUnit a b d χ z
  let F₁' := firstModeHalfWeightUnit d z

  let t₀ := Complex.exp (weightLog d z/2)
  let t₁ := Complex.exp (firstModeLog d z/2)

  have ht₀ : t₀ ≠ 0 := Complex.exp_ne_zero _
  have ht₁ : t₁ ≠ 0 := Complex.exp_ne_zero _

  have hf₀ : t₀^2 = Complex.exp (weightLog d z) := by
    dsimp only [t₀]
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring

  have hf₁ : t₁^2 = firstModePrefactor d z :=
    firstModeHalfWeight_sq hdz

  have hFi₀ :
      (↑F₀⁻¹ : Mat)=d7WeightInverse t₀ := rfl

  have hFi₁ :
      (↑F₁'⁻¹ : Mat)=d7WeightInverse t₁ := rfl

  have h0 :
      d7ShiftExit inside
        (d7PhysicalParametrix N₀ F₀ s ζ θ)
        (Complex.exp (weightLog d z)*v) =
      d7PhysicalParametrix N₀ F₀ .upperRight ζ θ :=
    hz

  rw [b21_shift_core N₀ F₀ s ζ θ inside
      t₀ _ v ht₀ hf₀ hFi₀,
    b21_unshifted N₀ F₀ .upperRight ζ θ] at h0

  have hCore :
      d7ShiftExit inside (b21Core s ζ θ) v =
        b21Core .upperRight ζ θ :=
    b21_core_cancel (N₀*F₀) F₀ _ _ h0

  change
    d7ShiftExit inside
      (d7PhysicalParametrix N₁ F₁' s ζ θ)
      (firstModePrefactor d z*v) =
    d7PhysicalParametrix N₁ F₁' .upperRight ζ θ

  calc
    _ = (↑(N₁*F₁') : Mat) *
        d7ShiftExit inside (b21Core s ζ θ) v *
        (↑F₁'⁻¹ : Mat) :=
      b21_shift_core N₁ F₁' s ζ θ inside
        t₁ _ v ht₁ hf₁ hFi₁
    _ = (↑(N₁*F₁') : Mat) *
        b21Core .upperRight ζ θ *
        (↑F₁'⁻¹ : Mat) := by rw [hCore]
    _ = _ := (b21_unshifted N₁ F₁' .upperRight ζ θ).symm

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The literal stopped first-mode row is analytic
    across the old positive model axis.

    The physical outgoing ray is not removed. -/
theorem firstModeStoppedH_positive_axis_analyticAt
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r
      dlo dhi μ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {Lc F₁ F₂ : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate
      (cartPoint a b) Lc G.Q.R G.Q.S
      dlo dhi G.Q.K)
    (C : Chart G.Q (cartPoint a b)
      (G.F true) F₁ F₂ D.Z D.Z₁ 1)
    (c : Fin p → ℂ) (ell : ℂ)
    (hq : 0 < q) (hd : 0 < d) (hu : 0 < u)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hTip : (G.E true).chart.tip=cartPoint a b)
    (hRad : ∀ tip : Bool, (G.E tip).ρ=ε^8)
    (hTube : ε^8 ≤ r)
    (hdhi : 0 < dhi)
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
    (hSmall : G.Q.K*(2*ε^8) ≤ G.Q.V⁻¹/8)
    (hμ : 0 < μ)
    (hAxis : μ*‖D.Z₁ 0‖ ≤ (-D.Z₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8) < μ/G.Q.V)
    {w : ℂ}
    (hIn : ‖w-(G.E true).chart.tip‖ <
      (G.E true).ρ)
    (hOther : (G.E false).ρ <
      ‖w-(G.E false).chart.tip‖)
    (hSrc : w ∉ range (physicalMomentPoint a b χ))
    (hIm : w.im ≠ 0)
    (hOld : (G.F true w).arg=0)
    (hPos : 0 < (G.F true w).re)
    (hBranch :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε (D.Z l)
          (curvedRoot a b χ (D.Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ))
    (j : Fin 2) :
    AnalyticAt ℂ
      (fun z => (firstModeStoppedH
        G q p a b u h R lam d ε (ε^8)
        χ c ell z).ofLp j) w := by

  classical

  let chart := G.F true

  let φ := fun z : ℂ =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  have hb := HS.graph.height_pos

  have hEnds : χ (-b)=a ∧ χ b=a :=
    ⟨HS.graph.left_end, HS.graph.right_end⟩

  have hCut : w ∉ curvedCut b χ := by
    intro hz
    apply hSrc
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hz

  have hTipK : cartPoint a b ∈ curvedCut b χ := by
    refine ⟨?_,?_⟩
    · rw [cartPoint_im]
      exact ⟨by linarith only [hb],le_rfl⟩
    · simp [cartPoint_re,cartPoint_im,hEnds.2]

  have hDisk : ‖w-cartPoint a b‖ < ε^8 := by
    simpa only [hTip,hRad] using hIn

  have hρ : 0 < ε^8 :=
    (norm_nonneg _).trans_lt hDisk

  have hInner : 0 < ‖w-cartPoint a b‖ := by
    apply norm_pos_iff.mpr
    intro he
    exact hCut ((sub_eq_zero.mp he).symm ▸ hTipK)

  have hw : w ∈ ball (cartPoint a b) G.Q.R := by
    rw [mem_ball,dist_eq_norm]
    linarith only [hDisk,hρ,hρR]

  have hModel : chart w ∈ ball (0:ℂ) G.Q.S := by
    rw [mem_ball,dist_zero_right]
    exact (C.forward_norm_le_dist_tip
      (ball_subset_closedBall hw)).trans_lt
        ((mul_lt_mul_of_pos_left
          (show ‖w-cartPoint a b‖ < 2*ε^8 by
            linarith only [hDisk,hρ])
          G.Q.U_pos).trans_le hρS)

  have hDomain (z : ℂ)
      (hz : ‖z-(G.E true).chart.tip‖ <
        (G.E true).ρ) :
      z ∈ firstModeLogDomain d := by
    apply HS.tube_subset
    change infDist z (curvedCut b χ) < r
    have hz' : ‖z-cartPoint a b‖ < ε^8 := by
      simpa only [hTip,hRad] using hz
    have H₀ := infDist_le_dist_of_mem (x:=z) hTipK
    rw [dist_eq_norm] at H₀
    exact (H₀.trans_lt hz').trans_le hTube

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

  have hDomN : ∀ᶠ z in 𝓝 w,
      z ∈ firstModeLogDomain d :=
    hInN.mono (fun z hz => hDomain z hz)

  -- Obtain the strict sign from the actual
  -- outgoing chart, not from a wedge assumption.

  have hTrueNeg (s : ℝ)
      (hs : s ∈ Ioo 0 (2*ε^8))
      (_ : ‖chart (cartPoint a b+s•I)‖=‖chart w‖) :
      (chart (cartPoint a b+s•I)).arg < 0 := by
    apply Complex.arg_neg_iff.mpr
    have H₀ := C.outward_vertical_signed_im_negative
      (ρ:=ε^8) hμ hAxis hρR hAngle hs
    simpa only [chart,one_mul,Complex.real_smul]
      using H₀

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  have hPnear :=
    firstModeUpperCircleValue_eventually_eq_upperRightAtOldExit
      (d:=d) (χ:=χ)
      (φ:=fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)) G.Q D C
      hqR hdhi hInner hDisk hρR hρS hSmall
      hOld hModel hPos hTrueNeg hBranch hDomN

  -- Analyticity of the fixed upperRight germ,
  -- exclusively with the literal first-mode weight.

  have hChart : AnalyticAt ℂ chart w := by
    have H₀ : DifferentiableOn ℂ chart
        (ball (cartPoint a b) G.Q.R) :=
      fun z hz => (C.forward z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
    exact H₀.analyticOnNhd isOpen_ball w hw

  let ζ (z : ℂ) :=
    (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z

  let N := firstModeOuterUnit a b d χ
  let Fh := firstModeHalfWeightUnit d

  let base (z : ℂ) :=
    d7PhysicalParametrix (N z) (Fh z)
      .upperRight (ζ z) (ζ z).arg

  have hζ : AnalyticAt ℂ ζ w :=
    analyticAt_const.mul hChart

  have hζPos : 0 < (ζ w).re := by
    simpa [ζ,chart,Complex.mul_re] using
      mul_pos (Real.rpow_pos_of_pos hqR (2/3:ℝ)) hPos

  have hζSlit : ζ w ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hζPos)

  let t := fun z : ℂ =>
    Complex.exp (firstModeLog d z/2)

  have ht : AnalyticAt ℂ t w :=
    ((firstModeLog_analyticOnNhd hd w
      (hDomain w hIn)).div_const (c:=(2:ℂ))).cexp'

  have hF (i k : Fin 2) :
      AnalyticAt ℂ (fun z => (↑(Fh z):Mat) i k) w :=
    (b19_weight_entries ht (Complex.exp_ne_zero _) i k).1

  have hFi (i k : Fin 2) :
      AnalyticAt ℂ (fun z => (↑(Fh z)⁻¹:Mat) i k) w :=
    (b19_weight_entries ht (Complex.exp_ne_zero _) i k).2

  have hN := b19_outer_entries HS hCut

  have hB (i k : Fin 2) :
      AnalyticAt ℂ
        (fun z => d7B0Inverse (ζ z) (ζ z).arg i k) w :=
    (physical_Airy_inverse_factors_analyticAt_principal
      hζSlit i k).1.comp hζ

  have hT (i k : Fin 2) :
      AnalyticAt ℂ
        (fun z => d7RightInverse (ζ z) (ζ z).arg i k) w :=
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
    b19_parametrix_isUnit (N w) (Fh w)
      .upperRight (Complex.slitPlane_ne_zero hζSlit)

  have hInv :=
    upper_nonsingular_matrix_inverse_entry_analyticAt
      hBase
      ((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero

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
        (fun z => (S z ᵥ* (base z)⁻¹) j) w := by
    simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    exact ((hS 0).mul (hInv 0 j)).add
      ((hS 1).mul (hInv 1 j))

  -- The lens label is none on BOTH sides
  -- and on the positive model axis itself.

  have hSlit : chart w ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hPos)

  have hArg := (Complex.continuousAt_arg hSlit).comp
    hChart.continuousAt

  have hAng : (chart w).arg ∈
      Ioo (-(2*Real.pi/3)) (2*Real.pi/3) := by
    change (G.F true w).arg ∈ _
    rw [hOld]
    constructor <;> linarith only [Real.pi_pos]

  have hAngN : ∀ᶠ z in 𝓝 w,
      (chart z).arg ∈ Ioo
        (-(2*Real.pi/3)) (2*Real.pi/3) :=
    hArg.tendsto.eventually
      (isOpen_Ioo.mem_nhds hAng)

  apply hRow.congr

  filter_upwards [hPnear,hAngN,hInN,hOtherN]
    with z hzP hzAng hzIn hzOther

  have hRegion :
      endpointCircleLensRegion true (chart z)=none := by
    simp only [endpointCircleLensRegion,
      if_neg (not_lt_of_ge hzAng.2.le),
      if_neg (not_lt_of_ge hzAng.1.le)]

  have hArgZ : (ζ z).arg=(chart z).arg :=
    Complex.arg_real_mul _
      (Real.rpow_pos_of_pos hqR _)

  have hP :
      firstModeUpperCircleValue
        (q:ℝ) (ε^8) a b d χ chart φ z=base z := by
    simpa only [base,N,Fh,ζ,hArgZ] using hzP

  simp only [firstModeStoppedH,
    if_neg (not_lt_of_ge hzOther.le),
    if_pos hzIn,if_true,WithLp.ofLp_toLp]

  change (S z ᵥ* (base z)⁻¹) j =
    (firstModeLensRow
      (endpointCircleLensRegion true (chart z))
      q p a b u h R lam d ε χ c ell z
      ᵥ* (firstModeUpperCircleValue
        (q:ℝ) (ε^8) a b d χ chart φ z)⁻¹) j

  rw [hRegion,hP]

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.firstModeUpperCircleValue_eventually_eq_upperRightAtOldExit

#print axioms Nuttall.DeficitII.firstModeStoppedH_positive_axis_analyticAt
