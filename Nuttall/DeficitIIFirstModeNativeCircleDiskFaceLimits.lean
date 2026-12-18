import Nuttall.DeficitIActualCircleSortedGraphStrictSides
import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- On a genuine native circle row, ordinary disk-side limits transfer
to the exact ordinary left/right graph-side limits. This does not turn
radial limits into unrestricted limits. The row can carry the first-mode
weight and any fixed component of its stopped H. -/
theorem firstMode_circle_native_ordinary_limits_of_disk_limits
    {F : Type*} [TopologicalSpace F]
    (H : ℂ → F) (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (tip : Bool) (slot : Fin 24)
    (hParent : j.1=Sum.inl (tip,Sum.inl slot))
    (X : ℝ → ℝ) {lo hi y : ℝ}
    (hRow : ∀ t∈Ioo lo hi, cartPoint (X t) t∈
      (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource)
    (hy : y ∈ Ioo lo hi) (hρ : 0 < (E tip).ρ) (hX : ContinuousAt X y)
    (hLo : y ≠ (E tip).chart.tip.im-(E tip).ρ)
    (hHi : y ≠ (E tip).chart.tip.im+(E tip).ρ) (inner outer : F) :
    let w := cartPoint (X y) y
    let A := (E tip).chart.tip
    let ρ := (E tip).ρ
    Tendsto H (𝓝[{z : ℂ | ‖z-A‖<ρ}] w) (𝓝 inner) →
    Tendsto H (𝓝[{z : ℂ | ρ<‖z-A‖}] w) (𝓝 outer) →
    Tendsto H (𝓝[{z : ℂ | z.re<X z.im}] w) (𝓝 (if A.re<w.re then inner else outer)) ∧
    Tendsto H (𝓝[{z : ℂ | X z.im<z.re}] w) (𝓝 (if A.re<w.re then outer else inner)) := by
  intro w A ρ hIn hOut
  have hwY : w.im = y := cartPoint_im _ _
  have hCirc := actual_stopped_atlas_native_circle_row_sphere E M R j tip slot hParent X hRow
  have hw : ‖w-A‖ = ρ := hCirc y hy
  have hSphere : ∀ᶠ t : ℝ in 𝓝 w.im, ‖cartPoint (X t) t-A‖=ρ := by
    rw [hwY]
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht using hCirc t ht
  have hW : w.re = X w.im := by rw [hwY]; exact cartPoint_re _ _
  have hS := actual_circle_sorted_graph_strict_sides E tip X hρ
    (hwY.symm ▸ hX) hW hw (hwY.symm ▸ hLo) (hwY.symm ▸ hHi) hSphere
  let West := {z : ℂ | z.re<X z.im}
  let East := {z : ℂ | X z.im<z.re}
  let In := {z : ℂ | ‖z-A‖<ρ}
  let Out := {z : ℂ | ρ<‖z-A‖}
  change (∀ᶠ z : ℂ in 𝓝 w,
      (z ∈ In ↔ if A.re<w.re then z∈West else z∈East) ∧
      (z ∈ Out ↔ if A.re<w.re then z∈East else z∈West)) at hS
  have hLe {U V : Set ℂ} (hh : ∀ᶠ z in 𝓝 w, z∈U → z∈V) :
      𝓝[U] w ≤ 𝓝[V] w := by
    refine le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr ?_)
    filter_upwards [hh.filter_mono (nhdsWithin_le_nhds (s:=U)),self_mem_nhdsWithin]
      with z hz hzu using hz hzu
  by_cases hc : A.re<w.re
  · have hWI : 𝓝[West] w ≤ 𝓝[In] w :=
      hLe (hS.mono (fun z hz hWz => hz.1.mpr (by simpa only [if_pos hc] using hWz)))
    have hEO : 𝓝[East] w ≤ 𝓝[Out] w :=
      hLe (hS.mono (fun z hz hEz => hz.2.mpr (by simpa only [if_pos hc] using hEz)))
    simpa only [if_pos hc] using And.intro (hIn.mono_left hWI) (hOut.mono_left hEO)
  · have hWO : 𝓝[West] w ≤ 𝓝[Out] w :=
      hLe (hS.mono (fun z hz hWz => hz.2.mpr (by simpa only [if_neg hc] using hWz)))
    have hEI : 𝓝[East] w ≤ 𝓝[In] w :=
      hLe (hS.mono (fun z hz hEz => hz.1.mpr (by simpa only [if_neg hc] using hEz)))
    simpa only [if_neg hc] using And.intro (hOut.mono_left hWO) (hIn.mono_left hEI)

end
end Nuttall.DeficitII
