import Nuttall.DeficitIPhysicalTipFullSlitSupport
import Nuttall.DeficitIEndpointPositivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! The true upward vertical exits *below* the auxiliary positive
model ray. The strict sign is from the actual M integral, not a
numerical check or a choice of Airy labels. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointMultiplier
open Nuttall.DeficitI.EndpointPositivity
open scoped Interval Topology
noncomputable section

theorem physical_upper_tip_phaseM_im_strict
    {a b u h R ε : ℝ} (hb : 0 < b) (hu : 0 < u) (hR : 0 < R) (hε : 0 ≤ ε) :
    (phaseM u h R ε (endpointPoint a b 1)).im < 0 := by
  let A := endpointPoint a b 1
  let D := phaseDenom u h A
  have hA : A.im = b := by simp [A,endpointPoint]
  have hA₀ : A ≠ 0 := by
    intro he
    rw [he,Complex.zero_im] at hA
    linarith
  have hDi (t : ℝ) : (D t).im = t*b := by
    simp [D,phaseDenom,Complex.mul_im,hA]
  have hD₀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : D t ≠ 0 := by
    by_cases he : t = 0
    · subst t
      simp [D,phaseDenom,hu.ne']
    intro H
    have hi := congrArg Complex.im H
    rw [hDi,Complex.zero_im] at hi
    exact (mul_ne_zero he hb.ne') hi
  have hDc : ContinuousOn D (Icc (0:ℝ) 1) := by
    unfold D phaseDenom
    fun_prop
  have hInt : IntervalIntegrable (fun t => (D t)⁻¹) volume 0 1 :=
    (hDc.inv₀ hD₀).intervalIntegrable_of_Icc (by norm_num)
  let J : ℂ := ∫ t in (0:ℝ)..1, (D t)⁻¹
  have hJ : J.im ≤ 0 := by
    have he : J.im = ∫ t in (0:ℝ)..1, ((D t)⁻¹).im := by
      symm
      simpa only [J,Complex.imCLM_apply] using Complex.imCLM.intervalIntegral_comp_comm hInt
    have hNeg : 0 ≤ ∫ t in (0:ℝ)..1, -(((D t)⁻¹).im) := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro t ht
      apply neg_nonneg.mpr
      rw [Complex.inv_im,hDi]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg ht.1 hb.le))
        (Complex.normSq_nonneg _)
    rw [intervalIntegral.integral_neg] at hNeg
    exact he.trans_le (neg_nonneg.mp hNeg)
  have hAi : (A⁻¹).im < 0 := by
    rw [Complex.inv_im,hA]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hb) (Complex.normSq_pos.mpr hA₀)
  change ((((2/R:ℝ):ℂ)*A⁻¹+(ε:ℂ)*J).im) < 0
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  have hCo : 0 < (2:ℝ)/R := div_pos (by norm_num) hR
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hCo hAi)
    (mul_nonpos_of_nonneg_of_nonpos hε hJ)

theorem physical_upper_chart_vertical_im_neg
    {H : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hQ : 0 < (chartQ H (I*(t:ℂ))).re)
    (hTilt : (chartQ H (I*(t:ℂ))).im < (chartQ H (I*(t:ℂ))).re) :
    (chartL H ((Real.pi:ℂ)*I) (I*(t:ℂ))).im < 0 := by
  let z := chartQ H (I*(t:ℂ))
  let g := (Complex.log z-(Real.pi:ℂ)*I)/3
  let ψ := Real.pi/2+2*g.im
  have hg : g.im=(z.arg-Real.pi)/3 := by
    unfold g
    rw [show (3:ℂ)=((3:ℝ):ℂ) by norm_num,Complex.div_ofReal_im]
    simp [Complex.sub_im,Complex.mul_im,Complex.log_im]
  have hzlo := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hQ)
  have hzhi := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hQ)
  have hArg : z.arg < Real.pi/4 := by
    have htan : Real.tan z.arg < 1 := by
      rw [Complex.tan_arg]
      exact (div_lt_one hQ).2 hTilt
    rw [← Real.arctan_tan hzlo hzhi,←Real.arctan_one]
    exact Real.arctan_lt_arctan_iff.mpr htan
  have hψlo : -Real.pi < ψ := by dsimp only [ψ]; linarith [Real.pi_pos]
  have hψhi : ψ < 0 := by dsimp only [ψ]; linarith
  have hSin : Real.sin ψ = Real.cos (2*g.im) := by simp [ψ,Real.sin_add]
  have hIm : (chartL H ((Real.pi:ℂ)*I) (I*(t:ℂ))).im =
      t*Real.exp (2*g.re)*Real.sin ψ := by
    change (I*(t:ℂ)*(Complex.exp g)^2).im = _
    rw [← Complex.exp_nat_mul _ 2,hSin]
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_re] <;> ring
  rw [hIm]
  exact mul_neg_of_pos_of_neg (mul_pos ht (Real.exp_pos _))
    (Real.sin_neg_of_neg_of_neg_pi_lt hψhi hψlo)

/-- The actual chart coefficient remains strictly below the diagonal
in the right half-plane near the upper endpoint. Consequently every
sufficiently short portion of the physical vertical ray maps to
the open lower-right model quadrant. -/
theorem physical_upper_chart_vertical_below_auxiliary
    {a b u h R ε : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u)
    (hh : 0 ≤ h) (hR : 0 < R) (hε : 0 ≤ ε) :
    let A := endpointPoint a b 1
    let H := endpointH (2*(A-(a:ℂ))) (endpointFactor b 1)
      (fun ξ => phaseM u h R ε (A+ξ))
    ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, t ∈ Ioo 0 s →
      let l := chartL H ((Real.pi:ℂ)*I) (I*(t:ℂ))
      0 < l.re ∧ l.im < 0 := by
  intro A H
  let Q := chartQ H
  let M := phaseM u h R ε A
  have hMi : M.im < 0 := physical_upper_tip_phaseM_im_strict (a := a) (h := h) hb hu hR hε
  have hQ0 : Q 0 = endpointFactor b 1 * M / 2 := by
    dsimp only [Q]
    rw [chartQ_zero]
    simp [H,endpointH,rootFactor_zero,M]
  have hQr0 : 0 < (Q 0).re := by
    rw [hQ0,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
    exact div_pos (endpoint_B0_phaseM_re_pos ha hb hu hh hR hε (Or.inl rfl)) (by norm_num)
  have hDQ : (Q 0).re-(Q 0).im = -(Real.sqrt b)*M.im := by
    rw [hQ0,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re,Complex.div_ofReal_im]
    simp [endpointFactor,Complex.mul_re,Complex.mul_im] <;> ring
  have hDQ0 : 0 < (Q 0).re-(Q 0).im := by
    rw [hDQ]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.sqrt_pos.2 hb)) hMi
  have hMH : AnalyticAt ℂ (fun ξ => phaseM u h R ε (A+ξ)) 0 :=
    phaseM_analytic_at_endpoint hu hh (by simpa [A,endpointPoint] using ha)
      (by simpa [A,endpointPoint,abs_of_pos hb] using hb)
  have hH : AnalyticAt ℂ H 0 := endpointH_analytic hMH
  have hQc : ContinuousAt Q 0 := continuousAt_const.mul (radialJ_analytic hH).continuousAt
  have hQlim : Tendsto Q (𝓝 0) (𝓝 (Q 0)) := hQc
  have hRelim : Tendsto Complex.re (𝓝 (Q 0)) (𝓝 ((Q 0).re)) :=
    Complex.continuous_re.continuousAt
  have hImlim : Tendsto Complex.im (𝓝 (Q 0)) (𝓝 ((Q 0).im)) :=
    Complex.continuous_im.continuousAt
  have hQr : ContinuousAt (fun ξ => (Q ξ).re) 0 := hRelim.comp hQlim
  have hQi : ContinuousAt (fun ξ => (Q ξ).im) 0 := hImlim.comp hQlim
  have hRlim : Tendsto (fun ξ => (Q ξ).re) (𝓝 0) (𝓝 ((Q 0).re)) := hQr
  have hDlim : Tendsto (fun ξ => (Q ξ).re-(Q ξ).im)
      (𝓝 0) (𝓝 ((Q 0).re-(Q 0).im)) := hQr.sub hQi
  have hRpos : ∀ᶠ ξ in 𝓝 (0:ℂ), 0 < (Q ξ).re :=
    hRlim.eventually (Ioi_mem_nhds hQr0)
  have hDpos : ∀ᶠ ξ in 𝓝 (0:ℂ), 0 < (Q ξ).re-(Q ξ).im :=
    hDlim.eventually (Ioi_mem_nhds hDQ0)
  obtain ⟨s,hs,hnear⟩ := Metric.eventually_nhds_iff_ball.mp (hRpos.and hDpos)
  refine ⟨s,hs,?_⟩
  intro t ht l
  have hx : I*(t:ℂ) ∈ ball (0:ℂ) s := by
    rw [mem_ball,dist_zero_right,Complex.norm_mul,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ht.1,one_mul]
    exact ht.2
  obtain ⟨hr,hd⟩ := hnear (I*(t:ℂ)) hx
  exact ⟨physical_upper_chart_vertical_re_pos ht.1 hr,
    physical_upper_chart_vertical_im_neg ht.1 hr (sub_pos.mp hd)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_tip_phaseM_im_strict
#print axioms Nuttall.DeficitI.physical_upper_chart_vertical_im_neg
#print axioms Nuttall.DeficitI.physical_upper_chart_vertical_below_auxiliary
