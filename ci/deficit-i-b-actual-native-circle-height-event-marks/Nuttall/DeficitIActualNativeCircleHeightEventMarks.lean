import Nuttall.DeficitICauchyNativeEndpointInjective

namespace Nuttall.DeficitI
open Complex Set
noncomputable section

/-- At the true native arclength circle coordinate the height speed
is the horizontal displacement divided by the radius. No wrapping
or orientation change is introduced. -/
theorem actual_circle_native_height_velocity
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24) (s : ℝ) :
    let y := fun t : ℝ => (E.cellPoint i t).im
    deriv y s=(E.cellVel i s).im ∧
      E.ρ*(E.cellVel i s).im=((E.cellPoint i s)-E.chart.tip).re := by
  intro y
  let u := cauchyLensCircleCellRadial E.o E.α E.β i
  have hJet : HasDerivAt (E.cellPoint i) (E.cellVel i s) s :=
    cauchyCirclePatch_hasDerivAt E.ρ_pos E.chart.tip u 1 s
  have hY : HasDerivAt y (E.cellVel i s).im s := by
    simpa only [y,Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hJet
  refine ⟨hY.deriv,?_⟩
  change E.ρ*(cauchyCirclePatchVel u E.ρ 1 s).im =
    (cauchyCirclePatch E.chart.tip u E.ρ 1 s-E.chart.tip).re
  simp only [cauchyCirclePatchVel,cauchyCirclePatch,cauchyCirclePoint,
    add_sub_cancel_left,Complex.ofReal_one,one_mul,circleMap_zero,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

/-- Every literal native frame circle child has finitely many height
event marks. Their levels include arbitrary shared atlas levels,
and all native stationary parameters are among the two actual
horizontal tangencies, independently of angular parametrization. -/
theorem actual_circle_native_finite_parameter_event_marks
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24)
    {levels : Set ℝ} (hLevels : levels.Finite) :
    let P := E.cellPoint i
    let H := fun s : ℝ => (P s).im
    let J := Icc 0 (E.cellLen i)
    let L := levels ∪ ({E.chart.tip.im-E.ρ,E.chart.tip.im+E.ρ}:Set ℝ)
    ({0,E.cellLen i} ∪ (J ∩ ((deriv H) ⁻¹' {0} ∪ H ⁻¹' L))).Finite ∧
      (∀ s∈J, deriv H s=0 → H s=E.chart.tip.im-E.ρ ∨ H s=E.chart.tip.im+E.ρ) := by
  intro P H J L
  let u := cauchyLensCircleCellRadial E.o E.α E.β i
  have hU : ‖u‖=1 := by simp [u,cauchyLensCircleCellRadial,E.o_unit]
  have hNorm (s : ℝ) : ‖P s-E.chart.tip‖=E.ρ :=
    cauchyCirclePoint_norm_sub_center hU E.ρ_pos.le E.chart.tip (1*s/E.ρ)
  have hSq (s : ℝ) :
      ((P s).re-E.chart.tip.re)^2 + ((P s).im-E.chart.tip.im)^2=E.ρ^2 := by
    have hh := congrArg (fun x : ℝ => x^2) (hNorm s)
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hh
    nlinarith only [hh]
  have hInj : InjOn P J := by
    intro s hs t ht he
    let idx : CauchyLensEndpointPiece := Sum.inl i
    have hS : s∈(E.analyticSource idx).support := by
      rw [E.analyticSource_support]
      exact hs
    have hT : t∈(E.analyticSource idx).support := by
      rw [E.analyticSource_support]
      exact ht
    apply E.analyticSource_injOn_support idx hS hT
    have hSP := E.analyticSource_point idx (show s∈E.support idx from hs)
    have hTP := E.analyticSource_point idx (show t∈E.support idx from ht)
    exact hSP.trans (he.trans hTP.symm)
  have hStation (s : ℝ) (_ : s∈J) (hs : deriv H s=0) :
      H s=E.chart.tip.im-E.ρ ∨ H s=E.chart.tip.im+E.ρ := by
    obtain ⟨hv,hx⟩ := actual_circle_native_height_velocity E i s
    change deriv H s=(E.cellVel i s).im at hv
    have hy : (E.cellVel i s).im=0 := hv.symm.trans hs
    rw [hy,mul_zero] at hx
    have hX : (P s).re-E.chart.tip.re=0 := hx.symm
    have hSq' : (H s-E.chart.tip.im)^2=E.ρ^2 := by
      have h₀ := hSq s
      rw [hX,zero_pow (by decide : 2≠0),zero_add] at h₀
      exact h₀
    have hFactor : (H s-E.chart.tip.im-E.ρ)*(H s-E.chart.tip.im+E.ρ)=0 := by
      nlinarith only [hSq']
    rcases mul_eq_zero.mp hFactor with h|h
    · exact Or.inr (by linarith only [h])
    · exact Or.inl (by linarith only [h])
  have hFib (y : ℝ) : (J ∩ H ⁻¹' {y}).Finite := by
    let R := Real.sqrt (E.ρ^2-(y-E.chart.tip.im)^2)
    let pPlus : ℂ := ⟨E.chart.tip.re+R,y⟩
    let pMinus : ℂ := ⟨E.chart.tip.re-R,y⟩
    have hImage : P '' (J ∩ H ⁻¹' {y}) ⊆ ({pPlus,pMinus}:Set ℂ) := by
      rintro _ ⟨s,hs,rfl⟩
      have hy : (P s).im=y := hs.2
      have h0 := hSq s
      rw [hy] at h0
      have hNon : 0 ≤ E.ρ^2-(y-E.chart.tip.im)^2 := by nlinarith only [h0,sq_nonneg ((P s).re-E.chart.tip.re)]
      have hR : R^2=E.ρ^2-(y-E.chart.tip.im)^2 := Real.sq_sqrt hNon
      have hFactor : ((P s).re-E.chart.tip.re-R)*((P s).re-E.chart.tip.re+R)=0 := by
        nlinarith only [h0,hR]
      rcases mul_eq_zero.mp hFactor with h|h
      · have he : P s=pPlus := Complex.ext (by change (P s).re=E.chart.tip.re+R; linarith only [h]) hy
        exact Or.inl he
      · have he : P s=pMinus := Complex.ext (by change (P s).re=E.chart.tip.re-R; linarith only [h]) hy
        exact Or.inr he
    have hp : ({pPlus,pMinus}:Set ℂ).Finite := (finite_singleton pMinus).insert pPlus
    exact (hp.subset hImage).of_finite_image (hInj.mono inter_subset_left)
  have hLF : L.Finite :=
    hLevels.union ((finite_singleton (E.chart.tip.im+E.ρ)).insert (E.chart.tip.im-E.ρ))
  have hPull : (J ∩ H ⁻¹' L).Finite := by
    apply (hLF.biUnion (fun y _ => hFib y)).subset
    intro s hs
    exact mem_iUnion₂.mpr ⟨H s,hs.2,hs.1,rfl⟩
  refine ⟨?_,hStation⟩
  apply (((finite_singleton (E.cellLen i)).insert (0:ℝ)).union hPull).subset
  rintro s (hs|⟨hs,hd|hy⟩)
  · exact Or.inl hs
  · exact Or.inr ⟨hs,Or.inr (hStation s hs hd)⟩
  · exact Or.inr ⟨hs,hy⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_circle_native_height_velocity
#print axioms Nuttall.DeficitI.actual_circle_native_finite_parameter_event_marks
