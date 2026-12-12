import Nuttall.DeficitICauchyActualNativeRefinementConstructors

namespace Nuttall.DeficitI
open Complex Set Filter
open scoped Topology

/-- A literal compact native child whose physical carrier stays on
a differentiable rail over height cannot have a stationary height
at an interior parameter. Endpoints are already event marks; this
uses neither an alternate arc nor a derivative of the padded source. -/
theorem actual_native_height_rail_child_nonstationary_interior
    {A : CauchyAnalyticSource} {P V : ℝ → ℂ}
    {len offset κ length : ℝ} (C : CauchyNativeParentArcCell A P V len offset κ length)
    (x : ℝ → ℝ)
    (hRail : ∀ t∈A.support, (A.point t).re = x (A.point t).im)
    {s : ℝ} (hs : s ∈ Ioo 0 length)
    (hx : DifferentiableAt ℝ x ((A.point s).im)) :
    (A.tangent s).im ≠ 0 := by
  let p : ℝ → ℂ := fun t => P (offset+t)
  let v : ℂ := V (offset+s)
  let u : ℝ → ℝ := fun t => (p t).im
  let r : ℝ → ℝ := fun t => (p t).re
  have hsC : s ∈ Icc 0 length := ⟨hs.1.le,hs.2.le⟩
  have hsA : s ∈ A.support := C.support.symm ▸ hsC
  have he : A.tangent s = v := C.tangent hsA
  have hX : DifferentiableAt ℝ x (u s) := by
    have hp : A.point s = p s := C.point hsA
    change DifferentiableAt ℝ x (p s).im
    rwa [← hp]
  have hP : HasDerivAt p v s := C.shortData.curveDeriv s hsC
  have hU : HasDerivAt u v.im s := by
    simpa only [u,Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hP
  have hR : HasDerivAt r v.re s := by
    simpa only [r,Function.comp_def,Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hP
  intro hzA
  have hz : v.im = 0 := (congrArg Complex.im he).symm.trans hzA
  have hU0 : HasDerivAt u 0 s := hz ▸ hU
  have hXU : HasDerivAt (x ∘ u) 0 s := by
    simpa only [zero_smul] using hX.hasDerivAt.scomp s hU0
  have hEq : r =ᶠ[𝓝 s] x ∘ u := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have htC : t ∈ Icc 0 length := ⟨ht.1.le,ht.2.le⟩
    have htA : t ∈ A.support := C.support.symm ▸ htC
    have hp : A.point t = p t := C.point htA
    have h := hRail t htA
    rw [hp] at h
    exact h
  have hR0 : HasDerivAt r 0 s := hXU.congr_of_eventuallyEq hEq
  have hr : v.re = 0 := hR.deriv.symm.trans hR0.deriv
  have hv : v = 0 := Complex.ext (by simpa using hr) (by simpa using hz)
  have hu : ‖v‖ = 1 := C.shortData.unit s hsC
  rw [hv,norm_zero] at hu
  exact zero_ne_one hu

end Nuttall.DeficitI
