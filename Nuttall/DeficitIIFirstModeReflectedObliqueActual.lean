import Nuttall.DeficitIIFirstModeReflectedObliqueDispatch
import Nuttall.DeficitIIFirstModeReflectedObliqueGerm

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix ComplexConjugate

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual regular positive oblique of the LOWER
    physical stopped disk.

    All local dispatch receipts are produced
    from B26, the signed Szego tube and the
    literal upper phase identity. -/
theorem firstModeStoppedH_lower_positiveOblique_analyticAt
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r
      dloU dhiU dloL dhiL : ℝ}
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
    (hEven : ∀ y ∈ Icc (-b) b,
      χ (-y)=χ y)
    (hTip : (G.E false).chart.tip =
      cartPoint a (-b))
    (hRad : ∀ tip : Bool, (G.E tip).ρ=ε^8)
    (hTube : ε^8 ≤ r)
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
    (hBranch :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε (DU.Z l)
          (curvedRoot a b χ (DU.Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ))
    {w : ℂ}
    (hIn : ‖w-(G.E false).chart.tip‖ <
      (G.E false).ρ)
    (hSrc : w ∉ range (physicalMomentPoint a b χ))
    (hIm : w.im ≠ 0)
    (hAngleL : (G.F false w).arg=2*Real.pi/3) :
    ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => (firstModeStoppedH
        G q p a b u h R lam d ε (ε^8)
        χ c ell z).ofLp j) w := by

  classical

  let chart := G.F true

  let ζ := fun z : ℂ =>
    (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z

  let φ := fun z =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  have hb := HS.graph.height_pos

  have hEnds : χ (-b)=a ∧ χ b=a :=
    ⟨HS.graph.left_end,HS.graph.right_end⟩

  -- Both genuine tips belong to the same cut.

  have hTipU : cartPoint a b ∈ curvedCut b χ := by
    refine ⟨?_,?_⟩
    · rw [cartPoint_im]
      exact ⟨by linarith only [hb],le_rfl⟩
    · simp [cartPoint_re,cartPoint_im,hEnds.2]

  have hTipL : cartPoint a (-b) ∈ curvedCut b χ := by
    refine ⟨?_,?_⟩
    · rw [cartPoint_im]
      exact ⟨le_rfl,by linarith only [hb]⟩
    · simp [cartPoint_re,cartPoint_im,hEnds.1]

  have hCenter :
      conj (cartPoint a (-b))=cartPoint a b := by
    apply Complex.ext <;>
      simp [cartPoint_re,cartPoint_im,
        Complex.conj_re,Complex.conj_im]

  have hNorm (z : ℂ) :
      ‖conj z-cartPoint a b‖ =
        ‖z-cartPoint a (-b)‖ := by
    rw [←hCenter,←map_sub,Complex.norm_conj]

  have hDisk : ‖w-cartPoint a (-b)‖ < ε^8 := by
    simpa only [hTip,hRad] using hIn

  have hDiskU : ‖conj w-cartPoint a b‖ < ε^8 := by
    rw [hNorm]
    exact hDisk

  have hρ : 0 < ε^8 :=
    (norm_nonneg _).trans_lt hDisk

  -- Signed log domains from the SAME Szego tube.

  have hDomain (z A : ℂ)
      (hA : A ∈ curvedCut b χ)
      (hz : ‖z-A‖ < ε^8) :
      z ∈ firstModeLogDomain d := by
    apply HS.tube_subset
    change infDist z (curvedCut b χ) < r
    have H := infDist_le_dist_of_mem (x:=z) hA
    rw [dist_eq_norm] at H
    exact (H.trans_lt hz).trans_le hTube

  have hDomU : conj w ∈ firstModeLogDomain d :=
    hDomain (conj w) (cartPoint a b) hTipU hDiskU

  -- Off-cut at the reflected point follows from
  -- the original lower source exclusion.

  have hCutU : conj w ∉ curvedCut b χ := by
    intro hz
    apply hSrc
    rw [physicalMomentPoint_range_eq hEnds]
    apply Or.inl
    change (conj w).im ∈ Icc (-b) b ∧
      (conj w).re=χ (conj w).im at hz
    rw [Complex.conj_im,Complex.conj_re] at hz
    have hy : w.im ∈ Icc (-b) b :=
      ⟨by linarith only [hz.1.2],
       by linarith only [hz.1.1]⟩
    exact ⟨hy,by simpa only [hEven _ hy] using hz.2⟩

  -- Admission to the actual reflected upper chart.

  have hv : conj w ∈ ball (cartPoint a b) G.Q.R := by
    rw [mem_ball,dist_eq_norm]
    linarith only [hDiskU,hρ,hρR]

  have hModel : chart (conj w) ∈ ball (0:ℂ) G.Q.S := by
    rw [mem_ball,dist_zero_right]
    exact (CU.forward_norm_le_dist_tip
      (ball_subset_closedBall hv)).trans_lt
        ((mul_lt_mul_of_pos_left
          (show ‖conj w-cartPoint a b‖ < 2*ε^8 by
            linarith only [hDiskU,hρ])
          G.Q.U_pos).trans_le hρS)

  -- Recover the upper model angle from the
  -- actual LOWER model angle.

  have hSpos : 0 < G.Q.S :=
    dist_nonneg.trans_lt (mem_ball.mp hModel)

  have hInv :=
    physicalEndpointInverse_reflection_on_common_ball
      DU DL hSpos hInvNear

  have hForward :
      G.F false w=conj (chart (conj w)) :=
    actual_forward_chart_conj_of_common_model_inverse
      CU CL hInv (ball_subset_closedBall hv) hModel

  have hUpperEq :
      chart (conj w)=conj (G.F false w) := by
    rw [hForward,Complex.conj_conj]

  have hNotPi : (G.F false w).arg ≠ Real.pi := by
    rw [hAngleL]
    linarith only [Real.pi_pos]

  have hAngleU :
      (G.F true (conj w)).arg= -(2*Real.pi/3) := by
    change (chart (conj w)).arg=_
    rw [hUpperEq,Complex.arg_conj,
      if_neg hNotPi,hAngleL]

  -- B26: all matrix and selector receipts.

  obtain ⟨hP,hζ,hUnit,hAdmitNear,
    hAngleNear,hPnear⟩ :=
    firstMode_reflected_oblique_dispatch_packet
      (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      G DU DL CU CL hInvNear hq hd HS
      hv hModel hCutU hDomU
      hρR hρS hAngleU

  -- The only remaining B24 input: hLocal.

  have hDiskN : ∀ᶠ z in 𝓝 w,
      ‖z-cartPoint a (-b)‖ < ε^8 :=
    ((show Continuous (fun z : ℂ =>
      ‖z-cartPoint a (-b)‖) by fun_prop).continuousAt.tendsto).eventually
        (Iio_mem_nhds hDisk)

  have hConj : Tendsto (conj : ℂ → ℂ)
      (𝓝 w) (𝓝 (conj w)) :=
    Complex.continuous_conj.tendsto w

  have hCutN : ∀ᶠ z in 𝓝 w,
      conj z ∉ curvedCut b χ :=
    hConj.eventually
      ((curvedCut_closed HS.graph.graph_cont)
        .isOpen_compl.mem_nhds hCutU)

  have hImN : ∀ᶠ z in 𝓝 w, z.im ≠ 0 :=
    Complex.continuous_im.continuousAt.tendsto.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds
        (show w.im ∈ ({0}:Set ℝ)ᶜ from hIm))

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  have hLocal : ∀ᶠ z in 𝓝 w,
      z ∈ firstModeLogDomain d ∧
      conj z ∈ firstModeLogDomain d ∧
      conj z ∉ curvedCut b χ ∧ z.im ≠ 0 ∧
      ζ (conj z) ≠ 0 ∧
      -(4/3:ℂ)*d7PolarPower ‖ζ (conj z)‖
        (ζ (conj z)).arg (3/2) =
          (q:ℂ)*φ (conj z) := by

    filter_upwards [hDiskN,hAdmitNear,hCutN,hImN]
      with z hzDisk hzAdmit hzCut hzIm

    obtain ⟨hzR,hzM,hzS⟩ := hzAdmit

    have hzDiskU :
        ‖conj z-cartPoint a b‖ < ε^8 := by
      rw [hNorm]
      exact hzDisk

    have hzζ : ζ (conj z) ≠ 0 :=
      mul_ne_zero
        (Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos hqR _).ne')
        (Complex.slitPlane_ne_zero hzS)

    refine ⟨
      hDomain z (cartPoint a (-b)) hTipL hzDisk,
      hDomain (conj z) (cartPoint a b) hTipU hzDiskU,
      hzCut,hzIm,hzζ,?_⟩

    have hBack :
        DU.Z (chart (conj z))=conj z :=
      CU.left _ (ball_subset_closedBall hzR)
        (ball_subset_closedBall hzM)

    have hφ :
        φ (conj z) =
          -(4/3:ℂ)*(chart (conj z))^(3/2:ℂ) := by
      simpa only [φ,hBack] using
        hBranch (chart (conj z))
          ⟨ball_subset_closedBall hzM,hzS⟩

    have hArg :
        (ζ (conj z)).arg=(chart (conj z)).arg :=
      Complex.arg_real_mul _
        (Real.rpow_pos_of_pos hqR _)

    have hScale :=
      d7_scaled_polar_three_halves
        (q:ℝ) hqR (Complex.slitPlane_ne_zero hzS)

    rw [hArg]

    change -(4/3:ℂ)*d7PolarPower
      ‖(((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart (conj z)‖
      (chart (conj z)).arg (3/2) = _

    rw [hScale,hφ]
    push_cast <;> ring

  -- Close the actual reflected germ using B24.

  exact firstMode_reflected_oblique_germ_of_dispatch
    G c ell hd hu HS hI hEven hSrc hIm hIn
    hP hζ hLocal hAngleNear hPnear

end
end Nuttall.DeficitII
