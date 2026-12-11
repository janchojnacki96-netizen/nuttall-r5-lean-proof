import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! Turn the true oriented side inequalities into one-sided filters,
without substituting model half-planes for physical west/east. -/
namespace Nuttall.DeficitI
open Complex Set Filter Metric
open scoped Topology
noncomputable section

theorem physical_upper_rotation_west_east_filters
    {A : ℂ} {L : ℂ → ℂ} {r s dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    {a δ : ℝ} {l₀ w₀ : ℂ} (hl₀ : l₀ ∈ closedBall (0:ℂ) s)
    (hVert : D.Z l₀ = w₀) (hδ : 0 < δ) :
    let rotate := fun θ : ℝ => l₀*Complex.exp ((θ:ℂ)*I)
    (∀ θ ∈ Ioo 0 δ, (D.Z (rotate θ)).re < a) →
    (∀ θ ∈ Ioo (-δ) 0, a < (D.Z (rotate θ)).re) →
    Tendsto (fun θ => D.Z (rotate θ)) (𝓝[>] (0:ℝ)) (𝓝[{z : ℂ | z.re < a}] w₀) ∧
      Tendsto (fun θ => D.Z (rotate θ)) (𝓝[<] (0:ℝ)) (𝓝[{z : ℂ | a < z.re}] w₀) := by
  intro rotate hWest hEast
  have hRot0 : rotate 0 = l₀ := by simp [rotate]
  have hRotC : Continuous rotate := by unfold rotate; fun_prop
  have hRot : Tendsto rotate (𝓝 (0:ℝ)) (𝓝 l₀) := by
    rw [← hRot0]
    exact hRotC.continuousAt
  have hw : Tendsto D.Z (𝓝 l₀) (𝓝 w₀) := by
    rw [← hVert]
    exact (D.analytic l₀ hl₀).continuousAt
  have ht := hw.comp hRot
  have hIio : ∀ᶠ θ : ℝ in 𝓝[>] (0:ℝ), θ < δ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have hIoi : ∀ᶠ θ : ℝ in 𝓝[<] (0:ℝ), -δ < θ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hδ))
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,hIio] with θ hs hu
    exact hWest θ ⟨hs,hu⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,hIoi] with θ hs hl
    exact hEast θ ⟨hl,hs⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_rotation_west_east_filters
