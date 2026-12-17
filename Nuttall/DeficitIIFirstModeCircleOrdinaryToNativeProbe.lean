import Nuttall.DeficitIActualCircleSortedGraphStrictSides
import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows

import Nuttall.DeficitIIFirstModeNativeCircleD9Probes

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- On the exact native graph, the ordinary west/east banks recover the disk-side banks. -/
theorem firstMode_circle_native_disk_limits_of_ordinary_limits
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
    (Tendsto H (𝓝[{z : ℂ | z.re<X z.im}] w) (𝓝 (if A.re<w.re then inner else outer)) ∧
    Tendsto H (𝓝[{z : ℂ | X z.im<z.re}] w) (𝓝 (if A.re<w.re then outer else inner))) →
    Tendsto H (𝓝[{z : ℂ | ‖z-A‖<ρ}] w) (𝓝 inner) ∧
    Tendsto H (𝓝[{z : ℂ | ρ<‖z-A‖}] w) (𝓝 outer) := by
  intro w A ρ hB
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
  · have hIW : 𝓝[In] w ≤ 𝓝[West] w :=
      hLe (hS.mono (fun z hz hIz => by simpa only [if_pos hc] using hz.1.mp hIz))
    have hOE : 𝓝[Out] w ≤ 𝓝[East] w :=
      hLe (hS.mono (fun z hz hOz => by simpa only [if_pos hc] using hz.2.mp hOz))
    obtain ⟨hl,hr⟩ := hB
    rw [if_pos hc] at hl hr
    exact ⟨hl.mono_left hIW,hr.mono_left hOE⟩
  · have hIE : 𝓝[In] w ≤ 𝓝[East] w :=
      hLe (hS.mono (fun z hz hIz => by simpa only [if_neg hc] using hz.1.mp hIz))
    have hOW : 𝓝[Out] w ≤ 𝓝[West] w :=
      hLe (hS.mono (fun z hz hOz => by simpa only [if_neg hc] using hz.2.mp hOz))
    obtain ⟨hl,hr⟩ := hB
    rw [if_neg hc] at hl hr
    exact ⟨hr.mono_left hIE,hl.mono_left hOW⟩

/-- Compose with the genuine oriented native arclength probe, without
replacing the normal limit by a trace along a different cell. -/
theorem firstMode_circle_native_probes_of_ordinary_graph_limits
    {V : Type*} [TopologicalSpace V]
    (H : ℂ → V) (E : Bool → CauchyLensEndpointAssemblyData)
    (M : D10NativeParentFamily) (R : D8StoppedArcRefinement M)
    (tip : Bool) (slot : Fin 24) (child : Fin (d8StoppedArcParents E M R (Sum.inl (tip,.inl slot))).count)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hCircle : circle tip=1 ∨ circle tip= -1) (s : ℝ)
    (hs : s∈(E tip).support (.inl slot))
    (X : ℝ→ℝ) {lo hi y : ℝ} (hy : y∈Ioo lo hi) (hX : ContinuousAt X y)
    (hLo : y ≠ (E tip).chart.tip.im-(E tip).ρ)
    (hHi : y ≠ (E tip).chart.tip.im+(E tip).ρ) (inner outer : V) :
    let j : D8StoppedArcIndex E M R := ⟨Sum.inl (tip,.inl slot),child⟩
    let A := (E tip).chart.tip
    let w := cartPoint (X y) y
    (∀ t∈Ioo lo hi, cartPoint (X t) t∈
      (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource) →
    (E tip).point (.inl slot) s=w →
    (Tendsto H (𝓝[{z : ℂ | z.re<X z.im}] w) (𝓝 (if A.re<w.re then inner else outer)) ∧
     Tendsto H (𝓝[{z : ℂ | X z.im<z.re}] w) (𝓝 (if A.re<w.re then outer else inner))) →
    ∀ τ : ℝ, τ=1 ∨ τ= -1 →
      Tendsto (fun v => H (d10StoppedProbe circle kind τ v j s))
        (𝓝[>] (0:ℝ)) (𝓝 (if circle tip*τ=1 then inner else outer)) := by
  intro j A w hRow hx hB
  obtain ⟨hI,hO⟩ := firstMode_circle_native_disk_limits_of_ordinary_limits H E M R j tip slot
    rfl X hRow hy (E tip).ρ_pos hX hLo hHi inner outer hB
  exact firstMode_circle_d9_probes_of_whole_side_limits circle kind tip slot child s H inner outer
    hCircle hs (by rwa [hx]) (by rwa [hx])

end
end Nuttall.DeficitII
