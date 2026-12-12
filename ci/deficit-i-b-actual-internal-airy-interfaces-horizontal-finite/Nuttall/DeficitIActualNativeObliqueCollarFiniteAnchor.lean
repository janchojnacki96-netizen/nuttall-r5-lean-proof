import Nuttall.DeficitICauchyNativeEndpointInjective
import Nuttall.DeficitIFiniteAnalyticHeightCritical
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Nuttall.DeficitI
open Complex Set Metric Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 1800000 in
/-- Every compact real interval strictly inside the same analytic
model chart has finite oblique height pullbacks, including intervals
starting at zero. The nonconstant seed may be elsewhere inside this
same open analytic interval. -/
theorem actual_oblique_chart_compact_finite_height_pullback_of_anchor
    (C : CauchyLensEndpointChart) (side : Bool) {lo hi r₀ : ℝ}
    (hIJ : Icc lo hi ⊆ Ioo (-C.R) C.R)
    (hr₀ : r₀ ∈ Ioo (-C.R) C.R)
    (hSeed : (C.velocity side r₀).im ≠ 0)
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    (Icc lo hi ∩ (fun t : ℝ => (C.point side t).im) ⁻¹' Levels).Finite := by
  let v := cauchyAiryLensDirection side
  let U := Ioo (-C.R) C.R
  let J := Icc lo hi
  let P := C.point side
  let H := fun s : ℝ => (P s).im
  have hJU : J⊆U := hIJ
  have hOpen (s : ℝ) (hs : s∈U) : v*(s:ℂ)∈ball (0:ℂ) C.R := by
    rw [mem_ball,dist_zero_right,norm_mul,cauchyAiryLensDirection_unit,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact abs_lt.mpr hs
  have hD : DifferentiableOn ℂ C.Z (ball (0:ℂ) C.R) :=
    fun z hz => (C.deriv z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
  have hZ : AnalyticOnNhd ℂ C.Z (ball (0:ℂ) C.R) :=
    hD.analyticOnNhd isOpen_ball
  have hHA : AnalyticOnNhd ℝ H U := by
    intro s hs
    have hLin : AnalyticAt ℝ (fun t : ℝ => v*(t:ℂ)) s :=
      (analyticAt_const).mul (Complex.ofRealCLM.analyticAt s)
    have hA : AnalyticAt ℝ P s := by
      change AnalyticAt ℝ (C.Z ∘ (fun t : ℝ => v*(t:ℂ))) s
      have ho : AnalyticAt ℝ C.Z (v*(s:ℂ)) := (hZ _ (hOpen s hs)).restrictScalars
      exact ho.comp (f := fun t : ℝ => v*(t:ℂ)) hLin
    change AnalyticAt ℝ (((fun z : ℂ => z.im)) ∘ P) s
    exact (Complex.imCLM.analyticAt (P s)).comp hA
  have hHJet : HasDerivAt H (C.velocity side r₀).im r₀ := by
    have hLin : HasDerivAt (fun t : ℝ => v*(t:ℂ)) v r₀ := by
      have he : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 r₀ := by
        exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      simpa only [mul_one] using he.const_mul v
    have hP : HasDerivAt P (C.velocity side r₀) r₀ := by
      change HasDerivAt (C.Z ∘ (fun t : ℝ => v*(t:ℂ))) (C.W (v*(r₀:ℂ))*v) r₀
      have hc := (C.deriv _ (ball_subset_closedBall (hOpen r₀ hr₀))).scomp r₀ hLin
      have he : v • C.W (v*(r₀:ℂ)) = C.W (v*(r₀:ℂ))*v := by rw [smul_eq_mul,mul_comm]
      rwa [he] at hc
    simpa only [H,Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt r₀ hP
  have hFib (y : ℝ) : (J ∩ H ⁻¹' {y}).Finite := by
    let f := fun t : ℝ => H t-y
    have hA : AnalyticOnNhd ℝ f U := hHA.sub analyticOnNhd_const
    have hPt : ∃ t∈U, f t≠0 := by
      by_contra! hn
      have he : H =ᶠ[𝓝 r₀] fun _ => y := by
        filter_upwards [isOpen_Ioo.mem_nhds hr₀] with t ht
        exact sub_eq_zero.mp (hn t ht)
      have h0 : HasDerivAt H 0 r₀ := (hasDerivAt_const r₀ y).congr_of_eventuallyEq he
      exact hSeed (hHJet.deriv.symm.trans h0.deriv)
    obtain ⟨t,ht,hn⟩ := hPt
    have hF := finite_height_critical_on_compact_analytic_piece
      isCompact_Icc hJU (convex_Ioo _ _).isPreconnected hA ht hn
    refine hF.subset ?_
    intro s hs
    exact ⟨hs.1,sub_eq_zero.mpr hs.2⟩
  change (J ∩ H ⁻¹' Levels).Finite
  apply (hLevels.biUnion (fun y _ => hFib y)).subset
  intro t ht
  exact mem_iUnion₂.mpr ⟨H t,ht.2,ht.1,rfl⟩

set_option maxHeartbeats 1800000 in
/-- A weaker real-analytic route: any genuine nonhorizontal height
velocity along the same model ray on its open disk suffices for
finite fibres of the actual compact collar. No monotone height,
nonzero velocity at every point, or transplanted axis is assumed. -/
theorem actual_oblique_collar_finite_height_pullback_of_anchor
    (E : CauchyLensEndpointAssemblyData) (k : Bool)
    (hStop : (E.collar k).stop<E.chart.R)
    {r₀ : ℝ} (hr₀ : r₀∈Ioo (-E.chart.R) E.chart.R)
    (hSeed : (E.chart.velocity (E.collar k).side r₀).im≠0)
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let A := E.analyticSource (Sum.inr (some k))
    (A.support ∩ (fun t => (A.point t).im) ⁻¹' Levels).Finite := by
  intro A
  let T := E.collar k
  let C := E.chart
  let J := Icc T.start T.stop
  let H := fun s : ℝ => (C.point T.side s).im
  have hJU : J ⊆ Ioo (-C.R) C.R := fun s hs =>
    ⟨by linarith only [C.R_nonneg,T.start_pos,hs.1],hs.2.trans_lt hStop⟩
  have hPull : (J ∩ H ⁻¹' Levels).Finite :=
    actual_oblique_chart_compact_finite_height_pullback_of_anchor C T.side hJU hr₀ hSeed hLevels
  let S := A.support ∩ (fun t => (A.point t).im) ⁻¹' Levels
  have hSupport : A.support=Icc 0 T.len := E.analyticSource_support (Sum.inr (some k))
  have hIm (s : ℝ) (hs : s∈A.support) : H (T.curveIndex s)=(A.point s).im := by
    have hS : s∈E.support (Sum.inr (some k)) := by
      change s∈Icc 0 T.len
      rw [← hSupport]
      exact hs
    have hP := E.analyticSource_point (Sum.inr (some k)) hS
    exact congrArg Complex.im ((T.point_index s).symm.trans hP.symm)
  have hImage : T.curveIndex '' S ⊆ J ∩ H ⁻¹' Levels := by
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨T.curveIndex_mem (hSupport ▸ hs.1),?_⟩
    change H (T.curveIndex s)∈Levels
    rw [hIm s hs.1]
    exact hs.2
  have hInj : InjOn T.curveIndex S := by
    intro s hs t ht he
    exact T.regular.inverse_strictMonoOn.injOn (hSupport ▸ hs.1) (hSupport ▸ ht.1) he
  exact (hPull.subset hImage).of_finite_image hInj

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_oblique_collar_finite_height_pullback_of_anchor

#print axioms Nuttall.DeficitI.actual_oblique_chart_compact_finite_height_pullback_of_anchor
