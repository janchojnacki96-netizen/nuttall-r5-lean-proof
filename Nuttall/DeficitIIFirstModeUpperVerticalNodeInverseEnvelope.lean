import Nuttall.DeficitIIFirstModeUpperShortVerticalCommonBanks
import Nuttall.DeficitIActualOutgoingVerticalChartRadiusSq
import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Mathlib.Analysis.Matrix.Normed

namespace Nuttall.DeficitII

open Complex Set Filter Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform inverse envelopes at the actual
    upper circle / vertical-ray attachment.

    Unlike B52, t = epsilon^8 is admitted.
    Both exit choices are bounded separately.
    No continuity of the selected PU at the
    physical node is required. -/
theorem firstMode_upper_vertical_node_inverse_envelope
    (G : D10ActualStoppedContour)
    {q : ℕ}
    {a b u h R lam d ε Xr L η B K r μ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (C : Chart G.Q (cartPoint a b)
      (G.F true) F₁ F₂
      (G.E true).chart.Z Z₁ 1)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hq : 0<q)
    (hu : 0<u)
    (hd : 0<d)
    (hTip : (G.E true).chart.tip=cartPoint a b)
    (hRad : (G.E true).ρ=ε^8)
    (hOut : (G.E true).o=I)
    (hTube : ε^8<r)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hμ : 0<μ)
    (hAxis : μ*‖Z₁ 0‖≤(-Z₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8)<μ/G.Q.V) :

    let w₀ := (G.E true).outRay 0

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    ∃ M : ℝ, 0≤M ∧
      ∀ᶠ z in 𝓝 w₀,

        endpointCircleLensRegion true
          (G.F true z)=none ∧

        ‖(PU z)⁻¹‖≤M ∧

        ‖firstModeOuterModelInv a b d χ z‖≤M := by

  classical
  intro w₀ φ PU

  have hb := HS.graph.height_pos
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq

  have hρ : 0<ε^8 := by
    rw [←hRad]
    exact (G.E true).ρ_pos

  have hCart (t : ℝ) :
      cartPoint a b+(t:ℂ)*I=cartPoint a (b+t) := by
    unfold cartPoint
    push_cast
    ring

  have hw₀ : w₀=cartPoint a (b+ε^8) := by
    change (G.E true).outRay 0=_
    unfold CauchyLensEndpointAssemblyData.outRay
      cauchyCircleOutRay
    rw [hTip,hRad,hOut]
    simp [cartPoint] <;> push_cast <;> ring

  have hNorm : ‖w₀-cartPoint a b‖=ε^8 := by
    rw [hw₀,←hCart,add_sub_cancel_left]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]

  have hwR : w₀∈ball (cartPoint a b) G.Q.R := by
    rw [mem_ball,dist_eq_norm,hNorm]
    linarith only [hρ,hρR]

  let chart := G.F true

  -- The wider native radius interval includes
  -- the attachment itself.

  have ht : ε^8∈Ioo 0 (2*ε^8) :=
    ⟨hρ,by linarith only [hρ]⟩

  have hp :=
    actual_outgoing_vertical_chart_regular_radius_packet
      (tip:=true) C hρ hρR hρS
      hμ hAxis hAngle (ε^8) ht

  have hQuadrant :
      0<(chart w₀).re ∧ (chart w₀).im<0 := by
    simpa only [chart,sideSign,if_true,
      one_mul,hCart,←hw₀] using
      (show _ ∧ _ from ⟨hp.2.1,hp.2.2.1⟩)

  have hChart : AnalyticAt ℂ chart w₀ := by
    have hc : DifferentiableOn ℂ chart
        (ball (cartPoint a b) G.Q.R) :=
      fun z hz =>
        ((C.forward z (ball_subset_closedBall hz)).1.differentiableAt).differentiableWithinAt
    exact hc.analyticOnNhd isOpen_ball w₀ hwR

  have hIm : w₀.im≠0 := by
    rw [hw₀,cartPoint_im]
    linarith only [hb,hρ]

  have hCut : w₀∉curvedCut b χ := by
    intro hz
    have hi := hz.1.2
    rw [hw₀,cartPoint_im] at hi
    linarith only [hi,hρ]

  have hTipK : cartPoint a b∈curvedCut b χ := by
    change (cartPoint a b).im∈Icc (-b) b ∧
      (cartPoint a b).re=χ (cartPoint a b).im
    rw [cartPoint_im,cartPoint_re,HS.graph.right_end]
    exact ⟨⟨by linarith only [hb],le_rfl⟩,rfl⟩

  have hDom : w₀∈firstModeLogDomain d := by
    apply HS.tube_subset
    change infDist w₀ (curvedCut b χ)<r
    have he := infDist_le_dist_of_mem (x:=w₀) hTipK
    rw [dist_eq_norm,hNorm] at he
    exact he.trans_lt hTube

  let ζ := fun z : ℂ =>
    (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z

  have hζ : AnalyticAt ℂ ζ w₀ :=
    analyticAt_const.mul hChart

  have hζSlit : ζ w₀∈slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [ζ,Complex.mul_re] using
      mul_pos (Real.rpow_pos_of_pos hqR (2/3:ℝ))
        hQuadrant.1

  let base := fun z =>
    d7PhysicalParametrix
      (firstModeOuterUnit a b d χ z)
      (firstModeHalfWeightUnit d z)
      .lowerRight (ζ z) (ζ z).arg

  obtain ⟨hBase,hUnit⟩ :=
    firstMode_fixed_sector_parametrix_analytic_unit
      HS hd hCut hDom .lowerRight hζ hζSlit

  have hBC : ContinuousAt base w₀ := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (hBase i j).continuousAt

  have hDet : (base w₀).det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero

  -- The actual exit coefficient is regular
  -- at this nonreal point off the old K.

  have hG :=
    actual_curvedG_and_phase_analytic_nonreal_off_cut
      (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      hb hu HS.graph.graph_cont
      HS.graph.left_end HS.graph.right_end
      (fun y hy => (HS.graph.graph_value y hy).1)
      hCut hIm

  obtain ⟨hrat,hgam⟩ :=
    firstMode_factors_analyticAt hd hDom.1

  have hf : AnalyticAt ℂ (firstModePrefactor d) w₀ := by
    unfold firstModePrefactor
    exact
      (((analyticAt_id :
        AnalyticAt ℂ (fun z : ℂ => z) w₀).cpow
          analyticAt_const hDom.1).mul hrat).mul hgam

  let coeff := fun z =>
    d7ExitCoefficient
      (firstModePrefactor d z) (φ z) (q:ℝ)

  have hCoeff : ContinuousAt coeff w₀ := by
    unfold coeff d7ExitCoefficient
    exact hf.continuousAt.mul
      ((analyticAt_const.mul hG.2).cexp').continuousAt

  let shift := fun z => base z*d7ExitShear (coeff z)

  have hShear :
      ContinuousAt (fun z => d7ExitShear (coeff z)) w₀ := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact tendsto_const_nhds
    · exact hCoeff.tendsto
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds

  have hSC : ContinuousAt shift w₀ :=
    hBC.mul hShear

  have hDetS : (shift w₀).det≠0 := by
    unfold shift
    rw [Matrix.det_mul,d7ExitShear_det,mul_one]
    exact hDet

  have hBi : ContinuousAt (fun z => (base z)⁻¹) w₀ :=
    (physical_matrix_inverse_continuousAt hDet).comp hBC

  have hSi : ContinuousAt (fun z => (shift z)⁻¹) w₀ :=
    (physical_matrix_inverse_continuousAt hDetS).comp hSC

  let Ni := firstModeOuterModelInv a b d χ

  have hNi : ContinuousAt Ni w₀ := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    exact
      (firstModeOuterModelInv_analyticAt_signed
        HS hCut i j).continuousAt

  let M := max (‖(base w₀)⁻¹‖+1)
    (max (‖(shift w₀)⁻¹‖+1) (‖Ni w₀‖+1))

  have hM : 0≤M :=
    (by positivity : 0≤‖(base w₀)⁻¹‖+1).trans
      (le_max_left _ _)

  have hBcap : ∀ᶠ z in 𝓝 w₀,
      ‖(base z)⁻¹‖≤‖(base w₀)⁻¹‖+1 :=
    (hBi.norm.eventually
      (Iio_mem_nhds (by linarith))).mono
        (fun _ hz => hz.le)

  have hScap : ∀ᶠ z in 𝓝 w₀,
      ‖(shift z)⁻¹‖≤‖(shift w₀)⁻¹‖+1 :=
    (hSi.norm.eventually
      (Iio_mem_nhds (by linarith))).mono
        (fun _ hz => hz.le)

  have hNcap : ∀ᶠ z in 𝓝 w₀,
      ‖Ni z‖≤‖Ni w₀‖+1 :=
    (hNi.norm.eventually
      (Iio_mem_nhds (by linarith))).mono
        (fun _ hz => hz.le)

  have hReN :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      hChart.continuousAt.tendsto).eventually
        (Ioi_mem_nhds hQuadrant.1)

  have hImN :=
    (Complex.continuous_im.continuousAt.tendsto.comp
      hChart.continuousAt.tendsto).eventually
        (Iio_mem_nhds hQuadrant.2)

  refine ⟨M,hM,?_⟩

  filter_upwards [hBcap,hScap,hNcap,hReN,hImN]
    with z hzB hzS hzN hzR hzI

  have hArg := abs_lt.mp
    (Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl hzR))

  have hNeg : (chart z).arg<0 :=
    Complex.arg_neg_iff.mpr hzI

  have hNoL : ¬ (chart z).arg< -(2*Real.pi/3) := by
    linarith only [hArg.1,Real.pi_pos]

  have hNoU : ¬ 2*Real.pi/3<(chart z).arg := by
    linarith only [hNeg,Real.pi_pos]

  have hSec :
      d7CircleTableSector (chart z).arg=.lowerRight := by
    simp only [d7CircleTableSector,
      if_neg hNoL,if_pos hNeg]

  have hArgZ : (ζ z).arg=(chart z).arg :=
    Complex.arg_real_mul _
      (Real.rpow_pos_of_pos hqR _)

  have hSecZ :
      d7CircleTableSector (ζ z).arg=Sector.lowerRight :=
    (congrArg d7CircleTableSector hArgZ).trans hSec

  refine ⟨?_,?_,?_⟩

  · change endpointCircleLensRegion true (chart z)=none
    simp only [endpointCircleLensRegion,
      if_neg hNoU,if_neg hNoL]

  · -- Bound both genuine exit choices.
    -- No continuity of the wedge selector.

    have hPU :
        PU z =
          if physicalSameRadiusExitWedge chart
            (cartPoint a b) I 1 (2*ε^8) z
          then shift z else base z := by

      change d7ShiftExit
        (decide (physicalSameRadiusExitWedge chart
          (cartPoint a b) I 1 (2*ε^8) z))
        (d7PhysicalParametrix
          (firstModeOuterUnit a b d χ z)
          (firstModeHalfWeightUnit d z)
          (d7CircleTableSector (chart z).arg)
          (ζ z) (chart z).arg)
        (coeff z)=_

      by_cases hwedge :
          physicalSameRadiusExitWedge chart
            (cartPoint a b) I 1 (2*ε^8) z
      · simp [hwedge,hSec,hSecZ,hArgZ,
          d7ShiftExit,shift,base]
      · simp [hwedge,hSec,hSecZ,hArgZ,
          d7ShiftExit,shift,base]

    rw [hPU]

    split_ifs

    · exact hzS.trans
        ((le_max_left _ _).trans (le_max_right _ _))

    · exact hzB.trans (le_max_left _ _)

  · exact hzN.trans
      ((le_max_right _ _).trans (le_max_right _ _))

end
end Nuttall.DeficitII


