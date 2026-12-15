import Nuttall.DeficitIISignedEndpointMultiplier
import Nuttall.DeficitIPhysicalEndpointChart

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set Metric Filter PhaseGraphSlope EndpointPositivity AnalyticEndpointChart
open scoped Topology
noncomputable section

/-- The actual signed multiplier has an invertible chart germ on either
tip. The Part I inverse theorem is reused, but not its nonsigned box. -/
theorem firstMode_exists_signed_endpoint_inverse
    {e lam σ : ℝ} (S : TempoA16Saddle e lam)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hbudget : 384*|S.a| ≤ e)
    (hσ : σ = 1 ∨ σ = -1) (κ : ℂ) :
    let A := endpointPoint S.a S.b σ
    let H := endpointH (2*(A-(S.a:ℂ))) (endpointFactor S.b σ)
      (fun ξ => phaseM S.u S.h S.R e (A+ξ))
    let L := chartL H κ
    let d := (chartScale H κ 0)^2
    ∃ Z : ℂ → ℂ,
      AnalyticAt ℂ Z 0 ∧ Z 0 = 0 ∧ HasDerivAt Z d⁻¹ 0 ∧
        (∀ᶠ ξ in 𝓝 (0:ℂ), Z (L ξ) = ξ) ∧
        (∀ᶠ ζ in 𝓝 (0:ℂ), L (Z ζ) = ζ) := by
  intro A H L d
  obtain ⟨hm, _, _, _, hPos⟩ := a19_signed_endpoint_input S he he1 hbudget hσ
  have hm0 : AnalyticAt ℂ (fun ξ => phaseM S.u S.h S.R e (A+ξ)) 0 :=
    hm 0 (Metric.mem_ball_self (by norm_num))
  have hHa : AnalyticAt ℂ H 0 := endpointH_analytic hm0
  have hH0 : 0 < (H 0).re := (by norm_num : (0:ℝ) < 2/27).trans_le hPos
  obtain ⟨hLa,hL0,hLd,hd0⟩ := endpoint_chart_local κ hHa hH0
  exact PhysicalEndpointChart.analytic_inverse_at_zero hLa hL0 hLd hd0

/-- A continuous inverse candidate with the same right-inverse identity
is the very same local germ, independently of the size of its disk. -/
theorem firstMode_endpoint_inverse_eventually_unique
    {L Z W : ℂ → ℂ}
    (hW : Tendsto W (𝓝 (0:ℂ)) (𝓝 (0:ℂ)))
    (hZL : ∀ᶠ ξ in 𝓝 (0:ℂ), Z (L ξ) = ξ)
    (hLW : ∀ᶠ z in 𝓝 (0:ℂ), L (W z) = z) :
    W =ᶠ[𝓝 (0:ℂ)] Z := by
  filter_upwards [hW.eventually hZL, hLW] with z h₁ h₂
  rw [h₂] at h₁
  exact h₁.symm

end
end Nuttall.DeficitII
