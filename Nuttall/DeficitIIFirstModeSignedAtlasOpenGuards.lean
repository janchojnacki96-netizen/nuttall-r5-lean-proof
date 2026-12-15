import Nuttall.DeficitICauchyLensEndpointAssembly
import Mathlib.Topology.Order.OrderClosed

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI
open scoped Topology
noncomputable section

/-- Each of the four nonhorizontal height anchors persists for a
convergent signed chart family on the same local parameter domain.
No claim of a stationary-free collar is needed. -/
theorem firstMode_eventually_signed_chart_anchors
    {ι : Type*} {l : Filter ι}
    (E : ι → Bool → CauchyLensEndpointAssemblyData)
    (E₀ : Bool → CauchyLensEndpointAssemblyData)
    (hSeed : ∀ tip side : Bool, ∃ t : ℝ, t ∈ Ioo (-(E₀ tip).chart.R) (E₀ tip).chart.R ∧
      ((E₀ tip).chart.velocity side t).im ≠ 0)
    (hRadius : ∀ tip, Tendsto (fun i => (E i tip).chart.R) l (𝓝 (E₀ tip).chart.R))
    (hVelocity : ∀ tip side t, t ∈ Ioo (-(E₀ tip).chart.R) (E₀ tip).chart.R →
      Tendsto (fun i => ((E i tip).chart.velocity side t).im) l
        (𝓝 ((E₀ tip).chart.velocity side t).im)) :
    ∀ᶠ i in l, ∀ tip side : Bool, ∃ t : ℝ, t ∈ Ioo (-(E i tip).chart.R) (E i tip).chart.R ∧
      ((E i tip).chart.velocity side t).im ≠ 0 := by
  have hOne (tip side : Bool) : ∀ᶠ i in l,
      ∃ t : ℝ, t ∈ Ioo (-(E i tip).chart.R) (E i tip).chart.R ∧
        ((E i tip).chart.velocity side t).im ≠ 0 := by
    obtain ⟨t,ht,hn⟩ := hSeed tip side
    have hR₁ : ∀ᶠ i in l, t < (E i tip).chart.R :=
      (hRadius tip).eventually (Ioi_mem_nhds ht.2)
    have hR₂ : ∀ᶠ i in l, -t < (E i tip).chart.R :=
      (hRadius tip).eventually (Ioi_mem_nhds (by linarith only [ht.1]))
    have hV : ∀ᶠ i in l, ((E i tip).chart.velocity side t).im ≠ 0 := by
      have hv : ∀ᶠ x in 𝓝 ((E₀ tip).chart.velocity side t).im, x ≠ 0 :=
        isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hn
      exact (hVelocity tip side t ht).eventually hv
    filter_upwards [hR₁,hR₂,hV] with i h₁ h₂ h₃
    exact ⟨t,⟨by linarith only [h₂],h₁⟩,h₃⟩
  filter_upwards [hOne false false,hOne false true,hOne true false,hOne true true] with i h₀ h₁ h₂ h₃
  intro tip side
  cases tip <;> cases side <;> assumption

/-- A positive real crossing of the limiting signed cut leaves room
for the physical panel of radius ρ, even when the tips move left. -/
theorem firstMode_eventually_positive_real_panel
    {ι : Type*} {l : Filter ι} (χ : ι → ℝ → ℝ) (ρ : ι → ℝ) {x₀ : ℝ}
    (hx : 0 < x₀) (hχ : Tendsto (fun i => χ i 0) l (𝓝 x₀))
    (hρ : Tendsto ρ l (𝓝 0)) :
    ∀ᶠ i in l, 0 < χ i 0-ρ i := by
  exact (hχ.sub hρ).eventually (Ioi_mem_nhds (by simpa only [sub_zero] using hx))

end
end Nuttall.DeficitII
