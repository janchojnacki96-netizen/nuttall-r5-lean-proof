import Nuttall.DeficitIPhysicalUpperVerticalRadialGrowth
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! The canonical radial result, which is near the tip from above,
provides ordinary local hypotheses around every sufficiently small
positive regular center. No input about H or its limits enters. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set TruncatedDeformation AnalyticEndpointChart
open scoped Topology
noncomputable section

theorem physical_upper_vertical_radial_ordinary_center_data
    {a b r s dlo dhi K : ℝ} {H : ℂ → ℂ}
    (hr : 0 < r) (hs : 0 < s)
    (hA : AnalyticAt ℂ (chartL H ((Real.pi:ℂ)*I)) 0)
    (hNonzero : deriv (chartL H ((Real.pi:ℂ)*I)) 0 ≠ 0)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b)
      (chartL H ((Real.pi:ℂ)*I)) r s dlo dhi K) :
    let L := chartL H ((Real.pi:ℂ)*I)
    let g := fun t : ℝ => L (I*(t:ℂ))
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      AnalyticAt ℂ L (cartPoint a (b+t)-cartPoint a b) ∧
      ∀ᶠ t' in 𝓝 t, ContinuousAt g t' ∧ D.Z (g t')=cartPoint a (b+t') ∧
        ∃ c > 0, HasDerivAt (fun v => Complex.normSq (g v)) c t' := by
  intro L g
  let line := fun t : ℝ => I*(t:ℂ)
  have hLineC : Continuous line := by unfold line; fun_prop
  have hLineT : Tendsto line (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
    have h : ContinuousAt line (0:ℝ) := hLineC.continuousAt
    change Tendsto line (𝓝 (0:ℝ)) (𝓝 (line 0)) at h
    simpa [line] using h
  have hAL : AnalyticAt ℂ L 0 := hA
  have hCan := hLineT.eventually hAL.eventually_analyticAt
  have hRad := physical_upper_vertical_radial_growth hr hs hA hNonzero D
  have hRad₀ : ∀ᶠ t in 𝓝 (0:ℝ), 0<t →
      g t ∈ ball (0:ℂ) s ∧ D.Z (g t)=cartPoint a (b+t) ∧
      0 < (D.Z₁ (g t)*g t).im ∧
      ∃ c > 0, HasDerivAt (fun v => Complex.normSq (g v)) c t :=
    eventually_inf_principal.mp hRad
  have hNear := (Filter.Eventually.and hCan hRad₀).eventually_nhds
  filter_upwards [hCan.filter_mono nhdsWithin_le_nhds,
    hNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hAt hAround ht
  have hline : cartPoint a (b+t)-cartPoint a b=line t := by
    unfold cartPoint line
    push_cast
    ring
  refine ⟨?_,?_⟩
  · rw [hline]
    exact hAt
  · filter_upwards [hAround,Ioi_mem_nhds ht] with v hv hPos
    have hL : ContinuousAt L (line v) := hv.1.continuousAt
    have hg : ContinuousAt g v := hL.comp (f:=line) hLineC.continuousAt
    exact ⟨hg,(hv.2 hPos).2.1,(hv.2 hPos).2.2.2⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_vertical_radial_ordinary_center_data
