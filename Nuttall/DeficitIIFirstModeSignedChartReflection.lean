import Nuttall.DeficitIIFirstModeSignedEndpointInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace Nuttall.DeficitII
open Complex Filter Nuttall.DeficitI.AnalyticEndpointChart
open scoped ComplexConjugate Topology
noncomputable section

/-- On the right half-plane of the exact chartQ, reflection commutes
with the principal logarithm and the signed Airy chart. -/
theorem firstMode_chartL_reflect_of_chartQ
    {Hp Hm : ℂ → ℂ} {κ ξ : ℂ}
    (hQ : chartQ Hm (conj ξ) = conj (chartQ Hp ξ))
    (hpos : 0 < (chartQ Hp ξ).re) :
    chartL Hm (conj κ) (conj ξ) = conj (chartL Hp κ ξ) := by
  have hn : (chartQ Hp ξ).arg ≠ Real.pi := by
    intro h
    exact (not_lt_of_ge hpos.le) (Complex.arg_eq_pi_iff.mp h).1
  unfold chartL chartScale
  rw [hQ, Complex.log_conj _ hn]
  simp only [map_mul, map_pow, ← Complex.exp_conj, map_div₀, map_sub, map_ofNat]

/-- Reflection of the two centered inverse germs follows by uniqueness;
it does not require the upper and lower collars to use the same radius. -/
theorem firstMode_signed_inverse_reflect_of_forward_charts
    {Lp Lm Zp Zm : ℂ → ℂ}
    (hZp : Tendsto Zp (𝓝 (0:ℂ)) (𝓝 (0:ℂ)))
    (hLeft : ∀ᶠ ξ in 𝓝 (0:ℂ), Zm (Lm ξ) = ξ)
    (hRight : ∀ᶠ z in 𝓝 (0:ℂ), Lp (Zp z) = z)
    (hReflect : ∀ᶠ ξ in 𝓝 (0:ℂ), Lm (conj ξ) = conj (Lp ξ)) :
    ∀ᶠ z in 𝓝 (0:ℂ), Zm z = conj (Zp (conj z)) := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    have H := Complex.continuous_conj.continuousAt (x := (0:ℂ))
    simpa [ContinuousAt] using H
  let W := fun z : ℂ => conj (Zp (conj z))
  have hW : Tendsto W (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := hc.comp (hZp.comp hc)
  have hInv : ∀ᶠ z in 𝓝 (0:ℂ), Lm (W z) = z := by
    filter_upwards [(hZp.comp hc).eventually hReflect,hc.eventually hRight] with z h₁ h₂
    change Lm (conj (Zp (conj z))) = z
    simp only [Function.comp_apply] at h₁
    rw [h₁,h₂,Complex.conj_conj]
  exact (firstMode_endpoint_inverse_eventually_unique hW hLeft hInv).symm

end
end Nuttall.DeficitII
