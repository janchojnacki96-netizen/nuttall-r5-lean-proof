import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Nuttall.DeficitI

open Complex Filter Set
open scoped ComplexConjugate Topology
noncomputable section

/-- Conjugating both argument and value preserves the complex
derivative, with the expected derivative conjugation. -/
theorem hasDerivAt_conj_reflected
    {f : ℂ → ℂ} {f' x : ℂ} (h : HasDerivAt f f' (conj x)) :
    HasDerivAt (fun z => conj (f (conj z))) (conj f') x := by
  have hC : Tendsto (conj : ℂ → ℂ) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_inf.mpr
    constructor
    · have h0 : Tendsto (conj : ℂ → ℂ) (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
        simpa using (Complex.continuous_conj.continuousAt :
          ContinuousAt (conj : ℂ → ℂ) (0:ℂ)).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · apply tendsto_principal.mpr
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      change conj t ≠ 0
      exact fun hz => ht' (by simpa using congrArg (conj : ℂ → ℂ) hz)
  have hO : Tendsto (conj : ℂ → ℂ) (𝓝 f') (𝓝 (conj f')) :=
    Complex.continuous_conj.continuousAt
  have hT := hO.comp (h.tendsto_slope_zero.comp hC)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine hT.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp [Function.comp_def, smul_eq_mul, map_mul, map_sub, map_add, Complex.conj_inv]

/-- Holomorphic reflection on an open physical domain. -/
theorem analyticOnNhd_conj_reflected
    {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hf : AnalyticOnNhd ℂ f V) :
    AnalyticOnNhd ℂ (fun z => conj (f (conj z))) ((conj : ℂ → ℂ) ⁻¹' V) := by
  have hO : IsOpen ((conj : ℂ → ℂ) ⁻¹' V) := hV.preimage Complex.continuous_conj
  apply DifferentiableOn.analyticOnNhd _ hO
  intro z hz
  have H : HasDerivAt (fun w => conj (f (conj w))) (conj (deriv f (conj z))) z :=
    hasDerivAt_conj_reflected (hf (conj z) hz).differentiableAt.hasDerivAt
  exact H.differentiableAt.differentiableWithinAt

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.hasDerivAt_conj_reflected
#print axioms Nuttall.DeficitI.analyticOnNhd_conj_reflected
