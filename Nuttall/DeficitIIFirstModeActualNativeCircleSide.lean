import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation
noncomputable section
set_option autoImplicit false

/-- The two strict halves exhaust every regular sorted native circle
point. Equality of abscissae forces an excluded extremal height. -/
theorem firstMode_actual_native_circle_horizontal_side
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (tip : Bool) (slot : Fin 24)
    (hParent : j.1=Sum.inl (tip,Sum.inl slot))
    (X : ℝ→ℝ) {lo hi y : ℝ} (hy : y∈Ioo lo hi)
    (hRow : ∀ t∈Ioo lo hi, cartPoint (X t) t∈
      (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource)
    (marks : Set ℝ) (hReg : y∉marks)
    (hExt : (E tip).chart.tip.im-(E tip).ρ∈marks ∧
      (E tip).chart.tip.im+(E tip).ρ∈marks) :
    X y < (E tip).chart.tip.re ∨ (E tip).chart.tip.re < X y := by
  let w := cartPoint (X y) y
  have hwY : w.im=y := cartPoint_im _ _
  have hwX : w.re=X y := cartPoint_re _ _
  have hSphere := actual_stopped_atlas_native_circle_row_sphere E M R j tip slot hParent X hRow y hy
  change ‖w-(E tip).chart.tip‖=(E tip).ρ at hSphere
  rw [←hwX]
  apply lt_or_gt_of_ne
  intro he
  have hs := congrArg (fun v : ℝ => v^2) hSphere
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,he,sub_self,zero_mul,zero_add] at hs
  have hprod :
      ((w.im-(E tip).chart.tip.im)+(E tip).ρ)*
      ((w.im-(E tip).chart.tip.im)-(E tip).ρ)=0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp hprod with hm|hp
  · have hh : y=(E tip).chart.tip.im-(E tip).ρ := by linarith only [hm,hwY]
    exact hReg (hh.symm ▸ hExt.1)
  · have hh : y=(E tip).chart.tip.im+(E tip).ρ := by linarith only [hp,hwY]
    exact hReg (hh.symm ▸ hExt.2)

end
end Nuttall.DeficitII
