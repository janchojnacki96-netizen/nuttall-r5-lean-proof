import Nuttall.DeficitIAnalyticEndpointChart

namespace Nuttall.DeficitI.AnalyticEndpointChart
open Complex Filter
open scoped Topology
noncomputable section

/-- Exact second jet of the literal forward endpoint chart. The numerical
coefficient comes from the radial fourth moment, not from differentiation
of an inverse that might not yet be matched to the physical chart. -/
theorem chartL_deriv_hasDerivAt_zero
    {H : ℂ → ℂ} (κ : ℂ) (hH : AnalyticAt ℂ H 0)
    (hR : 0 < (H 0).re) :
    HasDerivAt (deriv (chartL H κ))
      ((4/5:ℂ) * (deriv H 0 / H 0) * (chartScale H κ 0)^2) 0 := by
  let Q := chartQ H
  let S := chartScale H κ
  let A : ℂ → ℂ := fun z => (S z)^2
  have hQ := (radialJ_hasDerivAt_zero hH).const_mul (3/4:ℂ)
  have hQ' : HasDerivAt Q ((3/10:ℂ)*deriv H 0) 0 := by
    change HasDerivAt Q ((3/4:ℂ)*((2/5:ℂ)*deriv H 0)) 0 at hQ
    rwa [show (3/4:ℂ)*((2/5:ℂ)*deriv H 0)=(3/10:ℂ)*deriv H 0 by ring] at hQ
  have hQr : 0 < (Q 0).re := by
    change 0 < (chartQ H 0).re
    rw [chartQ_zero, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_re]
    positivity
  have hSlit : Q 0 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hQr)
  have hlog := (Complex.hasDerivAt_log hSlit).comp 0 hQ'
  have hsd := (hlog.sub_const κ).div_const (3:ℂ)
  have hS' : HasDerivAt S
      (S 0 * (((Q 0)⁻¹ * ((3/10:ℂ)*deriv H 0))/3)) 0 := by
    exact hsd.cexp
  have hAd : HasDerivAt A
      ((2/5:ℂ)*(deriv H 0/H 0)*(S 0)^2) 0 := by
    have hP := hS'.pow 2
    have hF0 : H 0 ≠ 0 := by
      intro he
      rw [he] at hR
      exact (lt_irrefl 0) hR
    convert hP using 1
    change _ = (2:ℂ)*(S 0)^1*
      (S 0 * ((Q 0)⁻¹ * ((3/10:ℂ)*deriv H 0)/3))
    rw [show Q 0 = H 0/2 from chartQ_zero H]
    field_simp [hF0] <;> ring
  have hQan : AnalyticAt ℂ Q 0 := analyticAt_const.mul (radialJ_analytic hH)
  have hLogAn : AnalyticAt ℂ Complex.log (Q 0) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hSlit] with z hz
    exact Complex.differentiableAt_log hz
  have hSAn : AnalyticAt ℂ S 0 :=
        analyticAt_cexp.comp (((hLogAn.comp hQan).sub analyticAt_const).div_const)

  have hAAn : AnalyticAt ℂ A 0 := hSAn.pow 2
  have hE : (fun z : ℂ => A z + z * deriv A z) =ᶠ[𝓝 (0:ℂ)] deriv (chartL H κ) := by
    filter_upwards [hAAn.eventually_analyticAt] with z hz
    have hnear : HasDerivAt (chartL H κ) (1*A z + z*deriv A z) z :=
      (hasDerivAt_id' z).mul hz.differentiableAt.hasDerivAt
    have hz' := hnear.deriv
    change A z + z*deriv A z = deriv (chartL H κ) z
    simpa only [one_mul] using hz'.symm
  have hD := ((hasDerivAt_id' (0:ℂ)).mul hAAn.deriv.differentiableAt.hasDerivAt)
  have hD' : HasDerivAt (fun z : ℂ => z*deriv A z)
      ((2/5:ℂ)*(deriv H 0/H 0)*(S 0)^2) 0 := by
    simpa only [Pi.mul_def,one_mul,zero_mul,add_zero,hAd.deriv] using hD
  have hSum := (hAd.add hD').congr_of_eventuallyEq hE.symm
  convert hSum using 1 <;> ring

end
end Nuttall.DeficitI.AnalyticEndpointChart

#print axioms Nuttall.DeficitI.AnalyticEndpointChart.chartL_deriv_hasDerivAt_zero
