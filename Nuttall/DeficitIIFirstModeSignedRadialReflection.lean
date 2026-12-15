import Nuttall.DeficitIAnalyticEndpointChart
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI.PhaseGraphSlope Nuttall.DeficitI.AnalyticEndpointChart
open scoped ComplexConjugate Interval
noncomputable section

/-- The actual multiplier, including the integral correction, is real
under reflection. No artificial replacement of the negative branch. -/
theorem firstMode_phaseM_reflect (u h R e : ℝ) (w : ℂ) :
    phaseM u h R e (conj w) = conj (phaseM u h R e w) := by
  simp only [phaseM, map_add, map_mul, map_inv₀, Complex.conj_ofReal,
    ← intervalIntegral.intervalIntegral_conj]
  have h (t : ℝ) : phaseDenom u h (conj w) t = conj (phaseDenom u h w t) := by
    simp only [phaseDenom, map_add, map_mul, Complex.conj_ofReal]
  simp only [h, map_inv₀]

/-- Reflection of the radial chart integral uses only values on its
own segment, so the exact local disk does not have to be enlarged. -/
theorem firstMode_chartQ_reflect_of_radial_segment
    {Hp Hm : ℂ → ℂ} {ξ : ℂ}
    (hH : ∀ t : ℝ, t ∈ Icc 0 1 →
      Hm ((t:ℂ)^2 * conj ξ) = conj (Hp ((t:ℂ)^2 * ξ))) :
    chartQ Hm (conj ξ) = conj (chartQ Hp ξ) := by
  have hh :
      (∫ t in (0:ℝ)..1, (t:ℂ)^2*Hm ((t:ℂ)^2 * conj ξ)) =
        ∫ t in (0:ℝ)..1, conj ((t:ℂ)^2*Hp ((t:ℂ)^2 * ξ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using ht
    dsimp only
    rw [hH t ht']
    simp only [map_mul, map_pow, Complex.conj_ofReal]
  rw [chartQ,chartQ,radialJ,radialJ,hh,intervalIntegral.intervalIntegral_conj]
  simp only [map_mul,map_div₀,map_ofNat]

end
end Nuttall.DeficitII
