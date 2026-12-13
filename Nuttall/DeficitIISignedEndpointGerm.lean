import Nuttall.DeficitIISignedEndpointMultiplier

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalEndpointChart
open scoped Topology

noncomputable section

theorem a19_actual_signed_chart_germ
    {e lam σ : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)
    (hσ : σ = 1 ∨ σ = -1) :
    let A := endpointPoint S.a S.b σ
    let B₀ := endpointFactor S.b σ
    let H := endpointH
      (2*(A-(S.a:ℂ))) B₀
      (fun z => phaseM S.u S.h S.R e (A+z))
    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let L := chartL H κ
    let d := (chartScale H κ 0)^2

    AnalyticAt ℂ L 0 ∧
    L 0 = 0 ∧
    HasDerivAt L d 0 ∧
    d ≠ 0 ∧

    ∃ Z : ℂ → ℂ,
      AnalyticAt ℂ Z 0 ∧
      Z 0 = A ∧
      HasDerivAt Z d⁻¹ 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ),
        Z (L z) = A+z) ∧
      (∀ᶠ z in 𝓝 (0:ℂ),
        L (Z z-A) = z) := by

  intro A B₀ H κ L d

  obtain ⟨hm,_,_,_,hH⟩ :=
    a19_signed_endpoint_input
      S he he1 hbudget hσ

  have hm₀ :=
    hm 0 (mem_ball_self
      (by norm_num : (0:ℝ) < 1/16))

  have hHa : AnalyticAt ℂ H 0 :=
    endpointH_analytic hm₀

  have hH₀ : 0 < (H 0).re :=
    (by norm_num : (0:ℝ) < 2/27).trans_le hH

  obtain ⟨hLa,hL0,hLd,hd⟩ :=
    endpoint_chart_local κ hHa hH₀

  obtain ⟨Z,hZa,hZ0,hZd,hleft,hright⟩ :=
    analytic_inverse_at_zero
      hLa hL0 hLd hd

  refine ⟨hLa,hL0,hLd,hd,
    fun z => A+Z z,
    analyticAt_const.add hZa,
    by simp [hZ0],
    hZd.const_add A,?_,?_⟩

  · filter_upwards [hleft] with z hz
    rw [hz]

  · filter_upwards [hright] with z hz
    rw [show A+Z z-A = Z z by ring]
    exact hz

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.a19_actual_signed_chart_germ
