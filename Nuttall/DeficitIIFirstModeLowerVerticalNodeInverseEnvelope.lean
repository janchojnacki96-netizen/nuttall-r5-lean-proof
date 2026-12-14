import Nuttall.DeficitIIFirstModeUpperVerticalNodeInverseEnvelope
import Nuttall.DeficitIIFirstModeLowerCircleLocalDispatch
import Nuttall.DeficitIAiryLowerReflection
import Nuttall.DeficitICauchyActualStoppedHOutwardChart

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
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix Matrix.Norms.Operator
  ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- Exact inverse norm under the restored-label
    reflection, including the totalized inverse. -/
private theorem b74_reflection_inverse_norm
    (A : Mat) :
    ‖(d7Reflection false A)⁻¹‖=‖A⁻¹‖ := by

  by_cases hA : IsUnit A.det

  · have hi :
        (d7Reflection false A)⁻¹ =
          d7Reflection false (A⁻¹) := by
      apply Matrix.inv_eq_left_inv
      rw [←d7Reflection_mul,
        Matrix.nonsing_inv_mul _ hA,
        d7Reflection_one]

    rw [hi,d7Reflection_norm]

  · have hz : A.det=0 := by
      by_contra hn
      exact hA (isUnit_iff_ne_zero.mpr hn)

    have hR : ¬IsUnit (d7Reflection false A).det := by
      intro h
      apply h.ne_zero
      rw [d7Reflection_det,hz,map_zero]

    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA,
      Matrix.nonsing_inv_apply_not_isUnit _ hR]

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform inverse envelopes at the actual
    LOWER circle / vertical-ray attachment.

    B71 is transported only through the
    literal reflected parametrix.

    The lower lens selector and outer inverse
    are checked independently.

    No reflection of c, Y2, S or H is used. -/
theorem firstMode_lower_vertical_node_inverse_envelope
    (G : D10ActualStoppedContour)
    {q : ℕ}
    {a b u h R lam d ε Xr L η B K r μ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {FU₁ FU₂ FL₁ FL₂ ZU₁ ZL₁ : ℂ → ℂ}
    (CU : Chart G.Q (cartPoint a b)
      (G.F true) FU₁ FU₂
      (G.E true).chart.Z ZU₁ 1)
    (CL : Chart G.Q (cartPoint a (-b))
      (G.F false) FL₁ FL₂
      (G.E false).chart.Z ZL₁ (-1))
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hq : 0<q) (hu : 0<u) (hd : 0<d)
    (hTipU : (G.E true).chart.tip=cartPoint a b)
    (hTipL : (G.E false).chart.tip=cartPoint a (-b))
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hOutU : (G.E true).o=I)
    (hOutL : (G.E false).o= -I)
    (hTube : ε^8<r)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hμ : 0<μ)
    (hAxis : μ*‖ZU₁ 0‖≤(-ZU₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8)<μ/G.Q.V) :

    let wL := (G.E false).outRay 0

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    let PL := lowerParametrixReflection PU

    ∃ M : ℝ, 0≤M ∧
      ∀ᶠ z in 𝓝 wL,

        endpointCircleLensRegion false
          (G.F false z)=none ∧

        ‖(PL z)⁻¹‖≤M ∧

        ‖firstModeOuterModelInv a b d χ z‖≤M := by

  classical
  intro wL φ PU PL

  let wU := (G.E true).outRay 0

  have hρ : 0<ε^8 := by
    rw [←hRad false]
    exact (G.E false).ρ_pos

  have hwU : wU=cartPoint a (b+ε^8) := by
    change (G.E true).outRay 0=_
    unfold CauchyLensEndpointAssemblyData.outRay
      cauchyCircleOutRay
    rw [hTipU,hRad true,hOutU]
    simp [cartPoint] <;> push_cast <;> ring

  have hwL : wL=cartPoint a (-b-ε^8) := by
    change (G.E false).outRay 0=_
    unfold CauchyLensEndpointAssemblyData.outRay
      cauchyCircleOutRay
    rw [hTipL,hRad false,hOutL]
    simp [cartPoint] <;> push_cast <;> ring

  have hConj : conj wL=wU := by
    rw [hwL,hwU]
    apply Complex.ext
    · simp only [Complex.conj_re,cartPoint_re]
    · simp only [Complex.conj_im,cartPoint_im]
      ring

  have hConjN :
      Tendsto (conj : ℂ→ℂ) (𝓝 wL) (𝓝 wU) := by
    rw [←hConj]
    exact Complex.continuous_conj.continuousAt

  -- B71: reuse the checked upper inverse cap.

  obtain ⟨D,hD,hUpperCap⟩ :=
    firstMode_upper_vertical_node_inverse_envelope
      (q:=q) (u:=u) (h:=h) (R:=R) (lam:=lam)
      G CU HS hq hu hd hTipU
      (hRad true) hOutU hTube hρR hρS
      hμ hAxis hAngle

  have hPCap : ∀ᶠ z in 𝓝 wL, ‖(PL z)⁻¹‖≤D := by

    filter_upwards [hConjN.eventually hUpperCap]
      with z hz

    have he :
        PL z=d7Reflection false (PU (conj z)) := by
      simp [PL,lowerParametrixReflection,
        d7Reflection,d7ReflectionGauge,d7EntryConj]

    rw [he,b74_reflection_inverse_norm]

    exact hz.2.1

  -- Independently admit the actual lower chart.

  have hZ :
      wL-cartPoint a (-b)=
        ((sideSign false*ε^8:ℝ):ℂ)*I := by
    rw [hwL]
    simp only [sideSign,Bool.false_eq_true,
      if_false,neg_one_mul]
    unfold cartPoint
    push_cast
    ring

  have hNorm :
      ‖wL-cartPoint a (-b)‖=ε^8 := by
    rw [hZ]
    simp only [sideSign,Bool.false_eq_true,
      if_false,neg_one_mul]
    rw [norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,
      abs_neg,abs_of_pos hρ]

  have hPhys :
      wL∈closedBall (cartPoint a (-b)) G.Q.R := by
    rw [mem_closedBall,dist_eq_norm,hNorm]
    linarith only [hρ,hρR]

  have hModel :
      G.F false wL∈closedBall (0:ℂ) G.Q.S := by
    rw [mem_closedBall,dist_zero_right]

    have he := CL.forward_norm_le_dist_tip hPhys
    rw [hNorm] at he

    exact he.trans
      ((mul_le_mul_of_nonneg_left
        (by linarith only [hρ] : ε^8≤2*ε^8)
        G.Q.U_pos.le).trans hρS)

  have hRe : 0<(G.F false wL).re :=
    (CL.outward_vertical_forward_re
      (tip:=false) hρ hZ hPhys hModel).2

  have hFC : ContinuousAt (G.F false) wL :=
    (CL.forward wL hPhys).1.continuousAt

  have hReN : ∀ᶠ z in 𝓝 wL,
      0<(G.F false z).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      hFC.tendsto).eventually (Ioi_mem_nhds hRe)

  have hTag : ∀ᶠ z in 𝓝 wL,
      endpointCircleLensRegion false
        (G.F false z)=none := by

    filter_upwards [hReN] with z hz

    have hArg := abs_lt.mp
      (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl hz))

    have hP : ¬2*Real.pi/3<(G.F false z).arg := by
      linarith only [hArg.2,Real.pi_pos]

    have hN : ¬(G.F false z).arg< -(2*Real.pi/3) := by
      linarith only [hArg.1,Real.pi_pos]

    simp only [endpointCircleLensRegion,
      if_neg hP,if_neg hN]

  -- The LOWER outer inverse is bounded by
  -- its own analyticity, not by an assumed
  -- reflection of the full physical row.

  have hCut : wL∉curvedCut b χ := by
    intro hz
    have he := hz.1.1
    rw [hwL,cartPoint_im] at he
    linarith only [he,hρ]

  let Ni := firstModeOuterModelInv a b d χ

  have hNi : ContinuousAt Ni wL := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    exact
      (firstModeOuterModelInv_analyticAt_signed
        HS hCut i j).continuousAt

  have hNCap : ∀ᶠ z in 𝓝 wL,
      ‖Ni z‖≤‖Ni wL‖+1 :=
    (hNi.norm.eventually
      (Iio_mem_nhds
        (show ‖Ni wL‖<‖Ni wL‖+1 by linarith))).mono
          (fun _ hz => hz.le)

  let M := max D (‖Ni wL‖+1)

  refine ⟨M,hD.trans (le_max_left _ _),?_⟩

  filter_upwards [hTag,hPCap,hNCap]
    with z ht hp hn

  exact ⟨ht,
    hp.trans (le_max_left _ _),
    hn.trans (le_max_right _ _)⟩

end
end Nuttall.DeficitII
