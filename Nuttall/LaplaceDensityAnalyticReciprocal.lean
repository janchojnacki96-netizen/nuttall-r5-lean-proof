import Nuttall.LaplaceDensityReciprocalCoefficients
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace Nuttall

open MeasureTheory Set Filter
open scoped Topology

/-- An analytic reciprocal supplies the endpoint regularity and the
normalized convolution in one step. The density's undamped moments
are conclusions, not input assumptions. -/
theorem analytic_reciprocal_density_moments
    {F f : ℝ → ℝ} (hF : AnalyticAt ℝ F 0) (hF₀ : F 0 ≠ 0)
    (hf : Measurable f) (hnn : ∀ t,0≤f t)
    (hi : IntegrableOn f (Ioi (0:ℝ)) volume)
    {ε : ℝ} (hε : 0<ε)
    (hL : ∀ s ∈ Ioo (0:ℝ) ε, weightedLaplaceDensity f 0 s=(F s)⁻¹) :
    (∀ n : ℕ, IntegrableOn (fun t => t^n*f t) (Ioi (0:ℝ)) volume) ∧
    ∀ n : ℕ,
      upperToeplitzConvolution (normalizedDerivZero F)
        (fun k => (-1:ℝ)^k*((∫ t in Ioi (0:ℝ), t^k*f t)/(k.factorial:ℝ))) n =
        if n=0 then 1 else 0 := by
  let G : ℝ → ℝ := fun s => (F s)⁻¹
  have hG : AnalyticAt ℝ G 0 := hF.inv hF₀
  have hrec : F*G =ᶠ[𝓝 (0:ℝ)] (fun _ => 1) := by
    filter_upwards [hF.continuousAt.eventually_ne hF₀] with s hs
    exact mul_inv_cancel₀ hs
  have hcont (n : ℕ) : ContinuousAt (iteratedDeriv n G) 0 := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm.continuous.continuousAt.comp
      ((hG.contDiffAt : ContDiffAt ℝ n G 0).continuousAt_iteratedFDeriv le_rfl)
  have H (n : ℕ) := normalizedDerivZero_eq_signed_densityMoment hf hnn hi hε hL n (hcont n)
  refine ⟨fun n => (H n).1,fun n => ?_⟩
  have he : normalizedDerivZero G = (fun k => (-1:ℝ)^k*((∫ t in Ioi (0:ℝ), t^k*f t)/(k.factorial:ℝ))) :=
    funext fun k => (H k).2
  rw [← he]
  exact normalizedDerivZero_reciprocal n hF.contDiffAt hG.contDiffAt hrec

#print axioms analytic_reciprocal_density_moments

end Nuttall
