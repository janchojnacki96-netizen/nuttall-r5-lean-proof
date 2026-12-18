import Nuttall.DeficitIPhysicalEndpointChartReflection
import Nuttall.DeficitIPhysicalEndpointInverseReflection
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Filter Metric Set PhaseGraphSlope EndpointMultiplier EndpointPositivity AnalyticEndpointChart
open scoped Topology ComplexConjugate
noncomputable section

/-- The literal two endpoint charts satisfy the Schwarz identity on
a full neighborhood. The common neighborhood is shrunk only to keep
the actual logarithms on their principal branches. -/
theorem physical_endpoint_chart_height_reflection_eventually
    {a b u h R eps : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hu : 0 < u) (hh : 0 ≤ h) (hR : 0 < R) (he : 0 ≤ eps) :
    let A := endpointPoint a b 1
    let C := 2*(A-(a:ℂ))
    let H := endpointH C (endpointFactor b 1) (fun ξ => phaseM u h R eps (A+ξ))
    let Am := endpointPoint a b (-1)
    let Cm := 2*(Am-(a:ℂ))
    let Hm := endpointH Cm (endpointFactor b (-1)) (fun ξ => phaseM u h R eps (Am+ξ))
    let κ := (Real.pi:ℂ)*I
    ∀ᶠ x in 𝓝 (0:ℂ), chartL Hm (-κ) (conj x) = conj (chartL H κ x) := by
  intro A C H Am Cm Hm κ
  have hA : A.im = b := by simp [A,endpointPoint]
  have hC : C ≠ 0 := by
    intro hz
    have h := congrArg Complex.im hz
    simp [C,Complex.mul_im,Complex.sub_im,hA] at h
    linarith only [hb,h]
  have hCn : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hM : AnalyticAt ℂ (fun ξ => phaseM u h R eps (A+ξ)) 0 :=
    phaseM_analytic_at_endpoint hu hh ha (by rw [hA,abs_of_pos hb]; exact hb)
  have hH : AnalyticAt ℂ H 0 := endpointH_analytic hM
  have hH0 : 0 < (H 0).re := by
    have H' := endpoint_B0_phaseM_lower ha hb hu hh hR he
      (show (1:ℝ)=1 ∨ (1:ℝ)= -1 from Or.inl rfl)
    have hh0 : H 0 = endpointFactor b 1 * phaseM u h R eps A := by
      simp [H,endpointH,rootFactor_zero]
    rw [hh0]
    exact H'.1.trans_le H'.2
  have hQ0 : 0 < (chartQ H 0).re := by
    rw [chartQ_zero, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_re]
    exact div_pos hH0 (by norm_num)
  have hQan : AnalyticAt ℂ (chartQ H) 0 := analyticAt_const.mul (radialJ_analytic hH)
  have hQre : ContinuousAt (fun x => (chartQ H x).re) (0:ℂ) :=
    Complex.continuous_re.continuousAt.comp hQan.continuousAt
  have heQ : ∀ᶠ x in 𝓝 (0:ℂ), 0 < (chartQ H x).re :=
    continuousAt_const.eventually_lt hQre hQ0
  filter_upwards [ball_mem_nhds (0:ℂ) hCn, heQ] with x hx hqx
  have hxn : ‖x‖ < ‖C‖ := by simpa [mem_ball,dist_eq_norm] using hx
  have hroot (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      0 < (1+((t:ℂ)^2*x)/C).re := by
    let z : ℂ := ((t:ℂ)^2*x)/C
    have ht' : ‖(t:ℂ)^2‖ ≤ 1 := by
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have hn : ‖z‖ < 1 := by
      dsimp only [z]
      rw [norm_div,norm_mul]
      apply (div_lt_iff₀ hCn).mpr
      rw [one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans_lt hxn
    have hren := Complex.abs_re_le_norm z
    have habs : -z.re ≤ |z.re| := neg_le_abs _
    change 0 < (1+z).re
    rw [Complex.add_re,Complex.one_re]
    linarith only [hn,hren,habs]
  exact physical_endpoint_chart_height_reflection a b u h R eps x hroot hqx

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_endpoint_chart_height_reflection_eventually
