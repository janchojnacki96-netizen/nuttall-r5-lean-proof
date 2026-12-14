import Nuttall.DeficitIIFirstModeHorizontalFluxMajorant

namespace Nuttall.DeficitII
open Complex Set Metric Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Continuity of Cauchy integration in the pole, using an integrable
density already divided by the denominator at the limiting pole. The
measure can be any of the original restricted native measures. -/
theorem continuousAt_cauchy_integral_from_weighted_density
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {γ : α → ℂ} {g : α → ℂ} {z₀ : ℂ} {d : ℝ} (hd : 0<d)
    (hγ : Measurable γ)
    (hclear : ∀ᵐ s ∂μ, d ≤ ‖γ s-z₀‖)
    (hI : Integrable (fun s => g s/(γ s-z₀)) μ) :
    ContinuousAt (fun z : ℂ => ∫ s, g s/(γ s-z) ∂μ) z₀ := by
  let old : α → ℂ := fun s => g s/(γ s-z₀)
  let K : ℂ → α → ℂ := fun z s => old s*((γ s-z₀)/(γ s-z))
  have hN : ∀ᶠ z : ℂ in 𝓝 z₀, ‖z-z₀‖<d/2 := by
    filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hd)] with z hz
    simpa only [Metric.mem_ball,dist_eq_norm] using hz
  have hdLo (z w : ℂ) (hz : ‖z-z₀‖<d/2) (hw : d≤‖w-z₀‖) :
      ‖w-z₀‖ ≤ 2*‖w-z‖ ∧ 0<‖w-z‖ := by
    have ht := norm_add_le (w-z) (z-z₀)
    rw [sub_add_sub_cancel] at ht
    constructor <;> linarith only [ht,hz,hw,hd]
  have hK : Tendsto (fun z => ∫ s, K z s ∂μ) (𝓝 z₀)
      (𝓝 (∫ s, K z₀ s ∂μ)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s => 2*‖old s‖)
    · apply Eventually.of_forall
      intro z
      exact hI.aestronglyMeasurable.mul
        ((hγ.sub measurable_const).div (hγ.sub measurable_const)).aestronglyMeasurable
    · filter_upwards [hN] with z hz
      filter_upwards [hclear] with s hs
      have hh := hdLo z (γ s) hz hs
      change ‖old s*((γ s-z₀)/(γ s-z))‖ ≤ 2*‖old s‖
      have hRatio : ‖(γ s-z₀)/(γ s-z)‖ ≤ 2 := by
        simpa only [Complex.norm_div] using ((div_le_iff₀ hh.2).2 hh.1)
      calc
        ‖old s*((γ s-z₀)/(γ s-z))‖ =
            ‖old s‖*‖(γ s-z₀)/(γ s-z)‖ := Complex.norm_mul _ _
        _ ≤ ‖old s‖*2 := mul_le_mul_of_nonneg_left hRatio (norm_nonneg _)
        _ = 2*‖old s‖ := mul_comm _ _
    · exact hI.norm.const_mul 2
    · filter_upwards [hclear] with s hs
      have hNZ : γ s-z₀≠0 := norm_pos_iff.mp (hd.trans_le hs)
      have hC : ContinuousAt (fun z : ℂ => γ s-z) z₀ := continuousAt_const.sub continuousAt_id
      exact (continuousAt_const.mul (continuousAt_const.div hC hNZ)).tendsto
  have hEq : ∀ᶠ z : ℂ in 𝓝 z₀, (∫ s, K z s ∂μ) = ∫ s, g s/(γ s-z) ∂μ := by
    filter_upwards [hN] with z hz
    apply integral_congr_ae
    filter_upwards [hclear] with s hs
    have h₀ : γ s-z₀≠0 := norm_pos_iff.mp (hd.trans_le hs)
    have h₁ : γ s-z≠0 := norm_pos_iff.mp (hdLo z (γ s) hz hs).2
    dsimp only [K,old]
    field_simp
  have h0 : (∫ s, K z₀ s ∂μ) = ∫ s, g s/(γ s-z₀) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hclear] with s hs
    have hNZ : γ s-z₀≠0 := norm_pos_iff.mp (hd.trans_le hs)
    simp only [K,old,div_self hNZ,mul_one]
  rw [h0] at hK
  exact hK.congr' hEq

end
end Nuttall.DeficitII
