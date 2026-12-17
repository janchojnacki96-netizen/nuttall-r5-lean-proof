import Nuttall.DeficitIIFirstModeActualNativeCircleSide
import Mathlib.Topology.Order.IntermediateValue

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation
noncomputable section
set_option autoImplicit false

/-- A regular circle graph cannot change horizontal half on one trimmed height interval. -/
theorem firstMode_actual_native_circle_trim_side
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (tip : Bool) (slot : Fin 24)
    (hParent : j.1=Sum.inl (tip,Sum.inl slot))
    (X : ℝ→ℝ) {lo hi α β : ℝ} (hα : lo<α) (hαβ : α≤β) (hβ : β<hi)
    (hRow : ∀ t∈Ioo lo hi, cartPoint (X t) t∈
      (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource)
    (marks : Set ℝ) (hReg : ∀ y∈Icc α β, y∉marks)
    (hExt : (E tip).chart.tip.im-(E tip).ρ∈marks ∧
      (E tip).chart.tip.im+(E tip).ρ∈marks)
    (hC : ContinuousOn X (Icc α β)) :
    (∀ y∈Icc α β, (cartPoint (X y) y).re<(E tip).chart.tip.re) ∨
    (∀ y∈Icc α β, (E tip).chart.tip.re<(cartPoint (X y) y).re) := by
  let c := (E tip).chart.tip.re
  have ht (y : ℝ) (hy : y∈Icc α β) : X y<c ∨ c<X y :=
    firstMode_actual_native_circle_horizontal_side E M R j tip slot hParent X
      ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩ hRow marks (hReg y hy) hExt
  have hNe (y : ℝ) (hy : y∈Icc α β) : X y≠c :=
    (ht y hy).elim ne_of_lt (fun h => ne_of_gt h)
  rcases ht α ⟨le_rfl,hαβ⟩ with hl|hr
  · left
    intro y hy
    rw [cartPoint_re]
    change X y<c
    by_contra! h
    have hc : ContinuousOn X (Icc α y) := hC.mono (fun _ hx => ⟨hx.1,hx.2.trans hy.2⟩)
    obtain ⟨z,hz,hval⟩ := intermediate_value_Icc hy.1 hc ⟨hl.le,h⟩
    exact hNe z ⟨hz.1,hz.2.trans hy.2⟩ hval
  · right
    intro y hy
    rw [cartPoint_re]
    change c<X y
    by_contra! h
    have hc : ContinuousOn X (Icc α y) := hC.mono (fun _ hx => ⟨hx.1,hx.2.trans hy.2⟩)
    obtain ⟨z,hz,hval⟩ := intermediate_value_Icc' hy.1 hc ⟨h,hr.le⟩
    exact hNe z ⟨hz.1,hz.2.trans hy.2⟩ hval

end
end Nuttall.DeficitII
