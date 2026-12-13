import Nuttall.DeficitIIFirstModeShortVerticalBanks
import Nuttall.DeficitIIFirstModeObliqueParametrixPacket
import Nuttall.DeficitIActualUpperSameRadiusExitWedgeAtVertical
import Nuttall.DeficitIActualStoppedHUpperKCommonOrdinaryBanks
import Nuttall.DeficitIIGenericArtificialEdgeFlux

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix Interval

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact matrix banks of the literal upper
    short-vertical parametrix.

    Independent of the homogeneous source row.
    The actual sector and exit wedge are retained. -/
theorem firstMode_upper_short_vertical_parametrix_banks
    (G : D10ActualStoppedContour)
    {q : ℕ}
    {a b u h R lam d ε t Xr L η B K r
      dlo dhi μ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {Lc F₁ F₂ : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate
      (cartPoint a b) Lc
      G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (cartPoint a b)
      (G.F true) F₁ F₂ D.Z D.Z₁ 1)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hq : 0<q)
    (hu : 0<u)
    (hd : 0<d)
    (ht : t∈Ioo 0 (ε^8))
    (hTube : ε^8≤r)
    (hdhi : 0<dhi)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hμ : 0<μ)
    (hAxis : μ*‖D.Z₁ 0‖≤(-D.Z₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8)<μ/G.Q.V) :

    let w := cartPoint a (b+t)

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let coeff := fun z =>
      d7ExitCoefficient
        (firstModePrefactor d z) (φ z) (q:ℝ)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    ‖w-cartPoint a b‖=t ∧

    (∀ᶠ z in 𝓝 w,
      endpointCircleLensRegion true
        (G.F true z)=none) ∧

    (∃ Pp Pm : Mat,

      Tendsto PU
        (𝓝[{z : ℂ | z.re<a}] w) (𝓝 Pp) ∧

      Tendsto PU
        (𝓝[{z : ℂ | a<z.re}] w) (𝓝 Pm) ∧

      Pp=Pm*upper (coeff w) ∧

      Pp.det≠0 ∧ Pm.det≠0) := by

  classical
  intro w φ coeff PU

  let west := 𝓝[{z : ℂ | z.re<a}] w
  let east := 𝓝[{z : ℂ | a<z.re}] w

  let chart := G.F true

  let ζ := fun z =>
    (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z

  let base := fun z =>
    d7PhysicalParametrix
      (firstModeOuterUnit a b d χ z)
      (firstModeHalfWeightUnit d z)
      .lowerRight (ζ z) (ζ z).arg

  have hρ := ht.1.trans ht.2
  have hb := HS.graph.height_pos
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq

  have hCart (s : ℝ) :
      cartPoint a b+(s:ℂ)*I=cartPoint a (b+s) := by
    unfold cartPoint
    push_cast
    ring

  have hNorm : ‖w-cartPoint a b‖=t := by
    rw [show w-cartPoint a b=(t:ℂ)*I by
      change cartPoint a (b+t)-cartPoint a b=_
      rw [←hCart t]
      ring]
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht.1]

  have hwR : w∈ball (cartPoint a b) G.Q.R := by
    rw [mem_ball,dist_eq_norm,hNorm]
    linarith only [ht.2,hρR,hρ]

  have ht' : t∈Ioo 0 (2*ε^8) :=
    ⟨ht.1,by linarith only [ht.2,hρ]⟩

  -- Genuine outgoing chart: right/lower quadrant.

  have hp :=
    actual_outgoing_vertical_chart_regular_radius_packet
      (tip:=true) C hρ hρR hρS
      hμ hAxis hAngle t ht'

  have hp' :
      chart w∈ball (0:ℂ) G.Q.S ∧
      0<(chart w).re ∧ (chart w).im<0 := by
    simpa only [chart,w,sideSign,if_true,
      one_mul,hCart] using
      (show _ ∧ _ ∧ _ from
        ⟨hp.1,hp.2.1,hp.2.2.1⟩)

  have hChart : AnalyticAt ℂ chart w := by
    have hc : DifferentiableOn ℂ chart
        (ball (cartPoint a b) G.Q.R) :=
      fun z hz =>
        ((C.forward z (ball_subset_closedBall hz)).1.differentiableAt).differentiableWithinAt
    exact hc.analyticOnNhd isOpen_ball w hwR

  have hIm : w.im≠0 := by
    rw [show w.im=b+t from cartPoint_im _ _]
    linarith only [hb,ht.1]

  have hCut : w∉curvedCut b χ := by
    intro hz
    have hi := hz.1.2
    rw [show w.im=b+t from cartPoint_im _ _] at hi
    linarith only [hi,ht.1]

  have hTipK : cartPoint a b∈curvedCut b χ := by
    change (cartPoint a b).im∈Icc (-b) b ∧
      (cartPoint a b).re=χ (cartPoint a b).im
    rw [cartPoint_im,cartPoint_re,HS.graph.right_end]
    exact ⟨⟨by linarith only [hb],le_rfl⟩,rfl⟩

  have hDom : w∈firstModeLogDomain d := by
    apply HS.tube_subset
    change infDist w (curvedCut b χ)<r
    have he := infDist_le_dist_of_mem (x:=w) hTipK
    rw [dist_eq_norm,hNorm] at he
    exact (he.trans_lt ht.2).trans_le hTube

  have hζ : AnalyticAt ℂ ζ w :=
    analyticAt_const.mul hChart

  have hζSlit : ζ w∈slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [ζ,Complex.mul_re] using
      mul_pos (Real.rpow_pos_of_pos hqR (2/3:ℝ))
        hp'.2.1

  -- B25: fixed analytic unshifted unit.

  obtain ⟨hBase,hUnit⟩ :=
    firstMode_fixed_sector_parametrix_analytic_unit
      HS hd hCut hDom .lowerRight hζ hζSlit

  have hBC : ContinuousAt base w := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (hBase i j).continuousAt

  have hDet : (base w).det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero

  -- Literal coefficient of the exit shear.

  have hG :=
    actual_curvedG_and_phase_analytic_nonreal_off_cut
      (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      hb hu HS.graph.graph_cont
      HS.graph.left_end HS.graph.right_end
      (fun y hy => (HS.graph.graph_value y hy).1)
      hCut hIm

  obtain ⟨hr,hg⟩ :=
    firstMode_factors_analyticAt hd hDom.1

  have hf : AnalyticAt ℂ (firstModePrefactor d) w := by
    unfold firstModePrefactor
    exact
      (((analyticAt_id :
        AnalyticAt ℂ (fun z : ℂ => z) w).cpow
          analyticAt_const hDom.1).mul hr).mul hg

  have hCoeff : ContinuousAt coeff w := by
    unfold coeff d7ExitCoefficient
    exact hf.continuousAt.mul
      ((analyticAt_const.mul hG.2).cexp').continuousAt

  have hShear : ContinuousAt
      (fun z => upper (coeff z)) w := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact tendsto_const_nhds
    · exact hCoeff.tendsto
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds

  -- Exact physical wedge, not an assumed jump.

  have hWedge :
      ∀ᶠ z in 𝓝 w,
        physicalSameRadiusExitWedge chart
          (cartPoint a b) I 1 (2*ε^8) z ↔ z.re<a := by
    simpa only [chart,w,Complex.real_smul,
      hCart,cartPoint_re] using
      actual_upper_sameRadius_exit_wedge_eq_west_near_outgoing_vertical
        D C hdhi ht hρR hρS hSmall hμ hAxis hAngle

  have hReN :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      hChart.continuousAt.tendsto).eventually
        (Ioi_mem_nhds hp'.2.1)

  have hImN :=
    (Complex.continuous_im.continuousAt.tendsto.comp
      hChart.continuousAt.tendsto).eventually
        (Iio_mem_nhds hp'.2.2)

  have hDispatch : ∀ᶠ z in 𝓝 w,
      endpointCircleLensRegion true (chart z)=none ∧
      PU z=(if z.re<a then base z*upper (coeff z)
        else base z) := by

    filter_upwards [hReN,hImN,hWedge]
      with z hzR hzI hzW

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
      simp only [d7CircleTableSector,if_neg hNoL,
        if_pos hNeg]

    have hArgZ : (ζ z).arg=(chart z).arg :=
      Complex.arg_real_mul _
        (Real.rpow_pos_of_pos hqR _)

    constructor
    · simp only [endpointCircleLensRegion,
        if_neg hNoU,if_neg hNoL]

    · change d7ShiftExit
        (decide (physicalSameRadiusExitWedge chart
          (cartPoint a b) I 1 (2*ε^8) z))
        (d7PhysicalParametrix
          (firstModeOuterUnit a b d χ z)
          (firstModeHalfWeightUnit d z)
          (d7CircleTableSector (chart z).arg)
          (ζ z) (chart z).arg)
        (coeff z)=_

      have hSecZ : d7CircleTableSector (ζ z).arg = Sector.lowerRight := by
        exact (congrArg d7CircleTableSector hArgZ).trans hSec
      by_cases hz : z.re<a
      · have he := hzW.mpr hz
        simp [he,hSec,hSecZ,hArgZ,d7ShiftExit,
          base,hz,d7ExitShear,upper]
      · have he : ¬ physicalSameRadiusExitWedge chart
            (cartPoint a b) I 1 (2*ε^8) z :=
          fun h => hz (hzW.mp h)
        simp [he,hSec,hSecZ,hArgZ,d7ShiftExit,base,hz]

  have hPW : Tendsto PU west
      (𝓝 (base w*upper (coeff w))) := by
    apply ((hBC.mul hShear).tendsto.mono_left
      nhdsWithin_le_nhds).congr'
    filter_upwards [
      hDispatch.filter_mono
        (show west≤𝓝 w from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in west,z.re<a)] with z hz hs
    simpa only [Pi.mul_apply, if_pos hs] using hz.2.symm

  have hPE : Tendsto PU east (𝓝 (base w)) := by
    apply (hBC.tendsto.mono_left
      nhdsWithin_le_nhds).congr'
    filter_upwards [
      hDispatch.filter_mono
        (show east≤𝓝 w from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in east,a<z.re)] with z hz hs
    simpa only [if_neg (not_lt_of_gt hs)] using hz.2.symm

  have hDetW : (base w*upper (coeff w)).det≠0 := by
    rw [Matrix.det_mul]
    change (base w).det*(d7ExitShear (coeff w)).det≠0
    rw [d7ExitShear_det,mul_one]
    exact hDet

  exact ⟨hNorm,
    hDispatch.mono (fun _ hz => hz.1),
    base w*upper (coeff w),
    base w,
    hPW,hPE,rfl,hDetW,hDet⟩

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual upper short vertical: the old source
    jump and the exit shear cancel on the same
    physical ordinary filters. -/
theorem firstMode_upper_short_vertical_common_banks
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε t Xr L η B K r
      dlo dhi μ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {Lc F₁ F₂ : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate
      (cartPoint a b) Lc
      G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (cartPoint a b)
      (G.F true) F₁ F₂ D.Z D.Z₁ 1)
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hq : 0<q) (hu : 0<u)
    (hh : 0<h) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-
      (9/4-2*Real.log 2)))
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (ht : t∈Ioo 0 (ε^8))
    (hTip : (G.E true).chart.tip=cartPoint a b)
    (hRad : (G.E true).ρ=ε^8)
    (hOther : (G.E false).ρ<
      ‖cartPoint a (b+t)-(G.E false).chart.tip‖)
    (hTube : ε^8≤r)
    (hdhi : 0<dhi)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hμ : 0<μ)
    (hAxis : μ*‖D.Z₁ 0‖≤(-D.Z₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8)<μ/G.Q.V) :

    let w := cartPoint a (b+t)

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    ∃ v : Row2,
      Tendsto H (𝓝[{z : ℂ | z.re<a}] w) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | a<z.re}] w) (𝓝 v) := by

  classical
  intro w ell H

  let west := 𝓝[{z : ℂ | z.re<a}] w
  let east := 𝓝[{z : ℂ | a<z.re}] w
  let chart := G.F true

  let φ := fun z =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  let coeff := fun z =>
    d7ExitCoefficient
      (firstModePrefactor d z) (φ z) (q:ℝ)

  let PU := firstModeUpperCircleValue
    (q:ℝ) (ε^8) a b d χ chart φ

  let S := firstModeLensRow none
    q p a b u h R lam d ε χ c ell

  obtain ⟨hNorm,hTag,hMatrices⟩ :=
    firstMode_upper_short_vertical_parametrix_banks
      (q:=q) (h:=h) (R:=R)
      (lam:=lam) (ε:=ε) (t:=t)
      G D C HS hq hu hd ht hTube hdhi
      hρR hρS hSmall hμ hAxis hAngle

  obtain ⟨Pp,Pm,hPW,hPE,hPJ,hDetW,hDet⟩ :=
    hMatrices

  -- B49: source banks, with the original coefficient c.

  obtain ⟨Sp,Sm,hSp,hSm,hSJ⟩ :=
    firstMode_vertical_none_row_banks
      (q:=q) (t:=t) c true HS hu hh hd ht.1
      ha hb₂ hDegree hR hI

  have hSJ' : Sp=Sm ᵥ* upper (coeff w) := by
    simpa only [coeff,d7ExitCoefficient,
      Complex.ofReal_natCast,w,if_true] using hSJ

  -- Exact cancellation of the two triangular jumps.

  obtain ⟨v,hW,hE⟩ :=
    d8ActualK_common_weighted_S_P_limits
      hSp hSm hPW hPE hSJ' hPJ hDetW hDet

  have hIn :
      ‖w-(G.E true).chart.tip‖<(G.E true).ρ := by
    rw [hTip,hRad,hNorm]
    exact ht.2

  have hInCont : Continuous (fun z : ℂ => ‖z-(G.E true).chart.tip‖) :=
    (continuous_id.sub continuous_const).norm
  have hOutCont : Continuous (fun z : ℂ => ‖z-(G.E false).chart.tip‖) :=
    (continuous_id.sub continuous_const).norm
  have hInN := (show ContinuousAt (fun z : ℂ => ‖z-(G.E true).chart.tip‖) w from hInCont.continuousAt).tendsto.eventually (Iio_mem_nhds hIn)
  have hOutN := (show ContinuousAt (fun z : ℂ => ‖z-(G.E false).chart.tip‖) w from hOutCont.continuousAt).tendsto.eventually (Ioi_mem_nhds hOther)

  have hLiteral :
      H =ᶠ[𝓝 w] (fun z => S z ᵥ* (PU z)⁻¹) := by

    filter_upwards [hInN,hOutN,hTag]
      with z hzIn hzOut hz

    simp only [H,firstModeStoppedH,
      if_neg (not_lt_of_ge hzOut.le),
      if_pos hzIn,if_true,WithLp.ofLp_toLp]

    change firstModeLensRow
      (endpointCircleLensRegion true (chart z))
      q p a b u h R lam d ε χ c ell z ᵥ*
      (PU z)⁻¹=_

    rw [hz]

  have hwEq : (fun z => S z ᵥ* (PU z)⁻¹) =ᶠ[west] H :=
    hLiteral.symm.filter_mono nhdsWithin_le_nhds
  have heEq : (fun z => S z ᵥ* (PU z)⁻¹) =ᶠ[east] H :=
    hLiteral.symm.filter_mono nhdsWithin_le_nhds
  exact ⟨v, hW.congr' hwEq, hE.congr' heEq⟩

end
end Nuttall.DeficitII
