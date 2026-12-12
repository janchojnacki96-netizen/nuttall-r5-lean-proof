import Nuttall.DeficitIPhysicalEndpointForwardSecondJet

namespace Nuttall.DeficitI.AnalyticEndpointChart
open Complex Filter Set
open scoped Topology
noncomputable section

/-- Differentiating the exact local inverse twice rules out constant
physical height in an oblique direction whose first jet is horizontal. -/
theorem endpoint_inverse_oblique_second_im_ne_zero
    {H Z : ℂ → ℂ} (κ v : ℂ) (hH : AnalyticAt ℂ H 0)
    (hR : 0 < (H 0).re) (hLog : 0 < (deriv H 0/H 0).im)
    (hZ : AnalyticAt ℂ Z 0) (hZ₀ : Z 0 = 0)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), chartL H κ (Z z) = z)
    (hv : v ≠ 0) (hHor : (deriv Z 0*v).im = 0) :
    (deriv (deriv Z) 0*v^2).im ≠ 0 := by
  let L := chartL H κ
  let l := (chartScale H κ 0)^2
  let d := deriv Z 0
  let e := deriv (deriv Z) 0
  let J := deriv H 0/H 0
  have hLocal := endpoint_chart_local κ hH hR
  have hL : AnalyticAt ℂ L 0 := hLocal.1
  have hL₀ : deriv L 0 = l := hLocal.2.2.1.deriv
  have hln : l ≠ 0 := hLocal.2.2.2
  have hLder : HasDerivAt (deriv L) ((4/5:ℂ)*J*l) 0 :=
    chartL_deriv_hasDerivAt_zero κ hH hR
  obtain ⟨U,hU,hUOpen,hU₀⟩ := mem_nhds_iff.mp hInv
  have hProd : ∀ᶠ z in 𝓝 (0:ℂ), (deriv L (Z z)) * deriv Z z = 1 := by
    have ht : Tendsto Z (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
      simpa only [hZ₀] using hZ.continuousAt.tendsto
    filter_upwards [ht.eventually hL.eventually_analyticAt,hZ.eventually_analyticAt,
      hUOpen.mem_nhds hU₀] with z hz hZz hzU
    have hi : (fun w : ℂ => L (Z w)) =ᶠ[𝓝 z] id := by
      filter_upwards [hUOpen.mem_nhds hzU] with w hw
      exact hU hw
    have hzd := hz.differentiableAt.hasDerivAt.comp z hZz.differentiableAt.hasDerivAt
    exact hzd.unique ((hasDerivAt_id z).congr_of_eventuallyEq hi)
  have hA : HasDerivAt (fun z => deriv L (Z z)) (((4/5:ℂ)*J*l)*d) 0 := by
    have hLder' : HasDerivAt (deriv L) ((4/5:ℂ)*J*l) (Z 0) := by rwa [hZ₀]
    exact hLder'.comp 0 hZ.differentiableAt.hasDerivAt
  have hZero : ((4/5:ℂ)*J*l*d)*d+l*e=0 := by
    have hp : HasDerivAt (fun z => deriv L (Z z)*deriv Z z)
        (((4/5:ℂ)*J*l*d)*d+l*e) 0 := by
      simpa only [Pi.mul_def,hZ₀,hL₀,d,e] using hA.mul hZ.deriv.differentiableAt.hasDerivAt
    exact hp.unique ((hasDerivAt_const (0:ℂ) (1:ℂ)).congr_of_eventuallyEq hProd)
  have hId : l*d=1 := by
    have hh := Filter.Eventually.self_of_nhds hProd
    simpa only [hZ₀,hL₀,d] using hh
  have hd : d ≠ 0 := by
    intro he
    simp [he] at hId
  have hc : e = -(4/5:ℂ)*J*d^2 := by
    have hex : l*(e- (-(4/5:ℂ)*J*d^2)) = 0 := by linear_combination hZero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hex).resolve_left hln)
  have hReal : d*v = (((d*v).re : ℝ):ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hHor
  have hn : (d*v).re ≠ 0 := by
    intro hz
    have hh : d*v = 0 := by rw [hReal, hz, Complex.ofReal_zero]
    exact mul_ne_zero hd hv hh
  change (e*v^2).im ≠ 0
  rw [show e*v^2 = -(4/5:ℂ)*J*(d*v)^2 by rw [hc]; ring,hReal]
  intro hz
  have hIm : (-(4/5:ℝ))*J.im*((d*v).re)^2=0 := by
    have hh : (-(4/5:ℂ)) = ((-(4/5:ℝ)):ℂ) := by norm_num
    rw [hh,← Complex.ofReal_pow] at hz
    simpa only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,mul_zero,zero_mul,
      add_zero,zero_add] using hz
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hLog)) (pow_ne_zero 2 hn) hIm

end
end Nuttall.DeficitI.AnalyticEndpointChart

#print axioms Nuttall.DeficitI.AnalyticEndpointChart.endpoint_inverse_oblique_second_im_ne_zero
