import Nuttall.DeficitIActualCircleSortedGraphStrictSides

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation LowerEndpointGraph
open scoped Topology
noncomputable section

/-- Invert the Part I sorted-face filter comparison. The four physical
first-mode graph-bank results can therefore be used on their exact
radial sides, with the bank swap preserved at left crossings. -/
theorem firstMode_circle_radial_banks_of_sorted
    {V : Type*} [TopologicalSpace V]
    (E : Bool → CauchyLensEndpointAssemblyData) (tip : Bool)
    (X : ℝ → ℝ) {w : ℂ} (hX : ContinuousAt X w.im) (hW : w.re = X w.im)
    (H : ℂ → V) (Hin Hout : V) :
    let A := (E tip).chart.tip
    let ρ := (E tip).ρ
    ‖w-A‖ = ρ →
    w.im ≠ A.im-ρ → w.im ≠ A.im+ρ →
    (∀ᶠ y : ℝ in 𝓝 w.im, ‖cartPoint (X y) y-A‖=ρ) →
    Tendsto H (𝓝[{z : ℂ | z.re<X z.im}] w) (𝓝 (if A.re<w.re then Hin else Hout)) →
    Tendsto H (𝓝[{z : ℂ | X z.im<z.re}] w) (𝓝 (if A.re<w.re then Hout else Hin)) →
    Tendsto H (𝓝[{z : ℂ | ‖z-A‖<ρ}] w) (𝓝 Hin) ∧
    Tendsto H (𝓝[{z : ℂ | ρ<‖z-A‖}] w) (𝓝 Hout) := by
  intro A ρ hw hLo hHi hSphere hWest hEast
  have hS := actual_circle_sorted_graph_strict_sides E tip X (E tip).ρ_pos hX hW hw hLo hHi hSphere
  let West := {z : ℂ | z.re<X z.im}
  let East := {z : ℂ | X z.im<z.re}
  let In := {z : ℂ | ‖z-A‖<ρ}
  let Out := {z : ℂ | ρ<‖z-A‖}
  change (∀ᶠ z : ℂ in 𝓝 w,
    (z∈In ↔ if A.re<w.re then z∈West else z∈East) ∧
    (z∈Out ↔ if A.re<w.re then z∈East else z∈West)) at hS
  have hLe {U W : Set ℂ} (hh : ∀ᶠ z in 𝓝 w, z∈U → z∈W) :
      𝓝[U] w ≤ 𝓝[W] w := by
    refine le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr ?_)
    filter_upwards [hh.filter_mono (nhdsWithin_le_nhds (s:=U)),self_mem_nhdsWithin]
      with z hz hzu using hz hzu
  by_cases hc : A.re<w.re
  · have hIW : 𝓝[In] w ≤ 𝓝[West] w :=
      hLe (hS.mono (fun z hz h => by simpa only [if_pos hc] using hz.1.mp h))
    have hOE : 𝓝[Out] w ≤ 𝓝[East] w :=
      hLe (hS.mono (fun z hz h => by simpa only [if_pos hc] using hz.2.mp h))
    exact ⟨by simpa only [if_pos hc] using hWest.mono_left hIW,
           by simpa only [if_pos hc] using hEast.mono_left hOE⟩
  · have hIE : 𝓝[In] w ≤ 𝓝[East] w :=
      hLe (hS.mono (fun z hz h => by simpa only [if_neg hc] using hz.1.mp h))
    have hOW : 𝓝[Out] w ≤ 𝓝[West] w :=
      hLe (hS.mono (fun z hz h => by simpa only [if_neg hc] using hz.2.mp h))
    exact ⟨by simpa only [if_neg hc] using hEast.mono_left hIE,
           by simpa only [if_neg hc] using hWest.mono_left hOW⟩

end
end Nuttall.DeficitII
