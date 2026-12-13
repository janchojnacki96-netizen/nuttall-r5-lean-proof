import Nuttall.DeficitIIFirstModeShortVerticalBanks
import Nuttall.DeficitIIFirstModeAiryCircleValues
import Nuttall.DeficitIActualShortOldVerticalTubeAndForwardReflection
import Nuttall.DeficitIPhysicalExteriorGReflection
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
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix ComplexConjugate

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lower short vertical cancellation.

    Only the upper parametrix bank receipt
    is transported by reflection.

    The lower source row is the original B49
    row with the original coefficient vector. -/
theorem firstMode_lower_short_vertical_common_banks
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε t Xr L η B K r μ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {F₁ F₂ Z Z₁ : Bool → ℂ → ℂ}
    (CU : Chart G.Q (cartPoint a b)
      (G.F true) (F₁ true) (F₂ true)
      (Z true) (Z₁ true) 1)
    (CL : Chart G.Q (cartPoint a (-b))
      (G.F false) (F₁ false) (F₂ false)
      (Z false) (Z₁ false) (-1))
    (hInv : ∀ z∈ball (0:ℂ) G.Q.S,
      Z false (conj z)=conj (Z true z))
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hu : 0<u) (hh : 0<h) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-
      (9/4-2*Real.log 2)))
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (ht : t∈Ioo 0 (ε^8))
    (hTip : ∀ tip,
      (G.E tip).chart.tip=cartPoint a (sideSign tip*b))
    (hRad : ∀ tip, (G.E tip).ρ=ε^8)
    (hρb : ε^8<b)
    (hTube : ε^8≤r)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hμ : 0<μ)
    (hAxis : μ*‖Z₁ true 0‖≤(-Z₁ true 0).re)
    (hAngle : G.Q.K*(2*ε^8)<μ/G.Q.V) :

    let wU := cartPoint a (b+t)
    let wL := cartPoint a (-b-t)

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let coeff := fun z =>
      firstModePrefactor d z*
        Complex.exp ((q:ℂ)*φ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    (∃ Pp Pm : Mat,
      Tendsto PU
        (𝓝[{z : ℂ | z.re<a}] wU) (𝓝 Pp) ∧
      Tendsto PU
        (𝓝[{z : ℂ | a<z.re}] wU) (𝓝 Pm) ∧
      Pp=Pm*upper (coeff wU) ∧
      Pp.det≠0 ∧ Pm.det≠0) →

    ∃ v : Row2,
      Tendsto H
        (𝓝[{z : ℂ | z.re<a}] wL) (𝓝 v) ∧
      Tendsto H
        (𝓝[{z : ℂ | a<z.re}] wL) (𝓝 v) := by

  classical
  intro wU wL ell φ coeff PU H hPU

  let PL := lowerParametrixReflection PU

  let west := 𝓝[{z : ℂ | z.re<a}] wL
  let east := 𝓝[{z : ℂ | a<z.re}] wL

  let S := firstModeLensRow none
    q p a b u h R lam d ε χ c ell

  have hb := HS.graph.height_pos
  have hρ := ht.1.trans ht.2

  have hConj : conj wL=wU := by
    apply Complex.ext <;>
      simp [wU,wL,cartPoint_re,cartPoint_im,
        Complex.conj_re,Complex.conj_im] <;> ring

  have hConjU : conj wU=wL := by
    rw [←hConj,Complex.conj_conj]

  have hTipKU : cartPoint a b∈curvedCut b χ := by
    change (cartPoint a b).im∈Icc (-b) b ∧
      (cartPoint a b).re=χ (cartPoint a b).im
    rw [cartPoint_im,cartPoint_re,HS.graph.right_end]
    exact ⟨⟨by linarith only [hb],le_rfl⟩,rfl⟩

  have hTipKL : cartPoint a (-b)∈curvedCut b χ := by
    change (cartPoint a (-b)).im∈Icc (-b) b ∧
      (cartPoint a (-b)).re=χ (cartPoint a (-b)).im
    rw [cartPoint_im,cartPoint_re,HS.graph.left_end]
    exact ⟨⟨le_rfl,by linarith only [hb]⟩,rfl⟩

  -- Existing actual geometry: opposite disk
  -- clearance and local forward reflection.

  have hGeo :=
    actual_short_old_vertical_tube_and_forward_reflection
      (M:=1) G.E G.Q G.F F₁ F₂ Z Z₁
      hTip hRad CU CL hInv ht hρb
      (by norm_num) hρR hρS hμ hAxis
      hAngle hTipKU

  have hLower : ∀ᶠ z in 𝓝 wL,
      G.F false z=conj (G.F true (conj z)) :=
    hGeo.2.2.2

  have hNormU : ‖wU-cartPoint a b‖=t := by
    rw [show wU-cartPoint a b=(t:ℂ)*I by
      unfold wU cartPoint
      push_cast
      ring]
    simp [norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ht.1]

  have hNormL : ‖wL-cartPoint a (-b)‖=t := by
    rw [show wL-cartPoint a (-b)= -(t:ℂ)*I by
      unfold wL cartPoint
      push_cast
      ring]
    simp [norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ht.1]

  have hDomU : wU∈firstModeLogDomain d := by
    apply HS.tube_subset
    change infDist wU (curvedCut b χ)<r
    have he := infDist_le_dist_of_mem (x:=wU) hTipKU
    rw [dist_eq_norm,hNormU] at he
    exact (he.trans_lt ht.2).trans_le hTube

  have hDomL : wL∈firstModeLogDomain d := by
    apply HS.tube_subset
    change infDist wL (curvedCut b χ)<r
    have he := infDist_le_dist_of_mem (x:=wL) hTipKL
    rw [dist_eq_norm,hNormL] at he
    exact (he.trans_lt ht.2).trans_le hTube

  -- Exact signed reflection of the exit coefficient.

  have hf :
      firstModePrefactor d wL =
        conj (firstModePrefactor d wU) := by
    rw [←exp_firstModeLog hDomL,
      ←exp_firstModeLog hDomU,
      ←hConjU,
      firstModeLog_conj_of_domain hd hDomU,
      Complex.exp_conj]

  have hφ : φ wL=conj (φ wU) := by
    rw [←hConjU]
    exact physicalExteriorPhase_height_reflection
      hu hb (by
        rw [show wU.im=b+t from cartPoint_im _ _]
        linarith only [ht.1])

  have hCoeff : coeff wL=conj (coeff wU) := by
    unfold coeff
    rw [hf,hφ,map_mul,←Complex.exp_conj,map_mul]
    simp

  -- Reflection preserves the ordinary physical
  -- west and east filters.

  have hConjN :
      Tendsto (conj : ℂ→ℂ) (𝓝 wL) (𝓝 wU) := by
    rw [←hConj]
    exact Complex.continuous_conj.continuousAt

  have hWithin (A : Set ℂ)
      (hA : MapsTo (conj : ℂ→ℂ) A A) :
      Tendsto (conj : ℂ→ℂ)
        (𝓝[A] wL) (𝓝[A] wU) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hConjN.mono_left nhdsWithin_le_nhds,
       (show ∀ᶠ z in 𝓝[A] wL, z ∈ A from self_mem_nhdsWithin).mono
         (fun z hz => hA hz)⟩

  have hCW : Tendsto (conj : ℂ→ℂ) west
      (𝓝[{z : ℂ | z.re<a}] wU) :=
    hWithin _ (fun z hz => by
      simpa only [mem_setOf_eq,Complex.conj_re] using hz)

  have hCE : Tendsto (conj : ℂ→ℂ) east
      (𝓝[{z : ℂ | a<z.re}] wU) :=
    hWithin _ (fun z hz => by
      simpa only [mem_setOf_eq,Complex.conj_re] using hz)

  obtain ⟨Pp,Pm,hPW,hPE,hPJ,hPd,hMd⟩ := hPU

  have hMC : Continuous (fun M : Mat => M.map conj) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Complex.continuous_conj.comp
      ((continuous_apply j).comp (continuous_apply i))

  have hPLW : Tendsto PL west (𝓝 (Pp.map conj)) :=
    hMC.continuousAt.tendsto.comp (hPW.comp hCW)

  have hPLE : Tendsto PL east (𝓝 (Pm.map conj)) :=
    hMC.continuousAt.tendsto.comp (hPE.comp hCE)

  have hUpper (v : ℂ) :
      (upper v).map conj=upper (conj v) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper]

  have hPLJ :
      Pp.map conj=(Pm.map conj)*upper (coeff wL) := by
    rw [hPJ,Matrix.map_mul (f:=conj),hUpper,←hCoeff]

  have hDet (M : Mat) (hM : M.det≠0) :
      (M.map conj).det≠0 := by
    have he : (M.map conj).det=conj M.det := by
      rw [Matrix.det_fin_two,Matrix.det_fin_two]
      change conj (M 0 0)*conj (M 1 1)-
        conj (M 0 1)*conj (M 1 0)=_
      rw [map_sub,map_mul,map_mul]
    rw [he]
    intro hz
    exact hM (by simpa only [Complex.conj_conj,map_zero]
      using congrArg (conj : ℂ→ℂ) hz)

  -- B49 on the LOWER physical source.
  -- No conjugation of c or S.

  obtain ⟨Sp,Sm,hSp,hSm,hSJ⟩ :=
    firstMode_vertical_none_row_banks
      (q:=q) (t:=t) (ε:=ε)
      (V:=firstModeLogDomain d)
      c false HS hu hh hd ht.1
      ha hb₂ hDegree hR hI

  have hSJ' : Sp=Sm ᵥ* upper (coeff wL) :=
    hSJ

  obtain ⟨v,hW,hE⟩ :=
    d8ActualK_common_weighted_S_P_limits
      hSp hSm hPLW hPLE hSJ' hPLJ
      (hDet Pp hPd) (hDet Pm hMd)

  -- Actual lower lens selector is none.
  -- Only positive real part of the reflected
  -- model coordinate is needed.

  have hCart (s : ℝ) :
      cartPoint a b+(s:ℂ)*I=cartPoint a (b+s) := by
    unfold cartPoint
    push_cast
    ring

  have ht' : t∈Ioo 0 (2*ε^8) :=
    ⟨ht.1,by linarith only [ht.2,hρ]⟩

  have hp :=
    actual_outgoing_vertical_chart_regular_radius_packet
      (tip:=true) CU hρ hρR hρS
      hμ hAxis hAngle t ht'

  have hRe : 0<(G.F true wU).re := by
    simpa only [wU,sideSign,if_true,one_mul,hCart]
      using hp.2.1

  have hBallU : wU∈closedBall (cartPoint a b) G.Q.R := by
    rw [mem_closedBall,dist_eq_norm,hNormU]
    linarith only [ht.2,hρR,hρ]

  have hFC : ContinuousAt (G.F true) wU :=
    (CU.forward _ hBallU).1.continuousAt

  have hReN : ∀ᶠ z in 𝓝 wU, 0<(G.F true z).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      hFC.tendsto).eventually (Ioi_mem_nhds hRe)

  have hTag : ∀ᶠ z in 𝓝 wL,
      endpointCircleLensRegion false (G.F false z)=none := by
    filter_upwards [hConjN.eventually hReN,hLower]
      with z hz hL

    have hre : 0<(G.F false z).re := by
      rw [hL,Complex.conj_re]
      exact hz

    have hArg := abs_lt.mp
      (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl hre))

    have hP : ¬ 2*Real.pi/3<(G.F false z).arg := by
      linarith only [hArg.2,Real.pi_pos]

    have hM : ¬ (G.F false z).arg< -(2*Real.pi/3) := by
      linarith only [hArg.1,Real.pi_pos]

    simp only [endpointCircleLensRegion,
      if_neg hP,if_neg hM]

  have hIn :
      ‖wL-(G.E false).chart.tip‖<(G.E false).ρ := by
    rw [hTip false,hRad false]
    simp only [sideSign,Bool.false_eq_true,if_false,
      neg_one_mul,hNormL]
    exact ht.2

  have hInN : ∀ᶠ z in 𝓝 wL,
      ‖z-(G.E false).chart.tip‖<(G.E false).ρ :=
    (show ContinuousAt (fun z : ℂ => ‖z-(G.E false).chart.tip‖) wL from
      ((continuous_id.sub continuous_const).norm).continuousAt).tendsto.eventually (Iio_mem_nhds hIn)

  have hLiteral : H =ᶠ[𝓝 wL] (fun z => S z ᵥ* (PL z)⁻¹) := by

    filter_upwards [hInN,hTag] with z hz hL

    simp only [H,firstModeStoppedH,if_pos hz,
      Bool.false_eq_true,if_false,WithLp.ofLp_toLp]

    change firstModeLensRow
      (endpointCircleLensRegion false (G.F false z))
      q p a b u h R lam d ε χ c ell z ᵥ*
      (PL z)⁻¹=_

    rw [hL] <;> rfl

  have hwEq : (fun z => S z ᵥ* (PL z)⁻¹) =ᶠ[west] H :=
    hLiteral.symm.filter_mono nhdsWithin_le_nhds
  have heEq : (fun z => S z ᵥ* (PL z)⁻¹) =ᶠ[east] H :=
    hLiteral.symm.filter_mono nhdsWithin_le_nhds
  exact ⟨v, hW.congr' hwEq, hE.congr' heEq⟩

end
end Nuttall.DeficitII
