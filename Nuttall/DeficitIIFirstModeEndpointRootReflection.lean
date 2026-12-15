import Nuttall.DeficitIEndpointPositivity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Nuttall.DeficitI.EndpointPositivity Nuttall.DeficitI.AnalyticEndpointChart
open scoped ComplexConjugate
noncomputable section

/-- On the exact small relative disk the square-root argument lies
strictly to the right of the logarithm cut. -/
theorem firstMode_one_add_endpoint_ratio_re_pos
    {ξ c : ℂ} (h : ‖ξ‖ < ‖c‖) :
    0 < (1 + ξ/c).re := by
  have hc : 0 < ‖c‖ := (norm_nonneg ξ).trans_lt h
  have hn : ‖ξ/c‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one hc).2 h
  have hab := (Complex.abs_re_le_norm (ξ/c)).trans_lt hn
  have hlo := (abs_lt.mp hab).1
  simp only [Complex.add_re,Complex.one_re]
  linarith only [hlo]

/-- Reflection of the actual square-root factor, not a sign choice
made independently on the two endpoint disks. -/
theorem firstMode_rootFactor_reflect
    {ξ c B : ℂ} (h : ‖ξ‖ < ‖c‖) :
    rootFactor (conj c) (conj B) (conj ξ) = conj (rootFactor c B ξ) := by
  have hre := firstMode_one_add_endpoint_ratio_re_pos h
  have hn : (1 + ξ/c).arg ≠ Real.pi := by
    intro hp
    exact (not_lt_of_ge hre.le) (Complex.arg_eq_pi_iff.mp hp).1
  have hArg : 1 + conj ξ / conj c = conj (1 + ξ/c) := by
    simp only [map_add,map_one,map_div₀]
  unfold rootFactor
  rw [hArg, Complex.log_conj _ hn]
  simp only [map_mul, ← Complex.exp_conj, map_div₀, map_ofNat]

/-- The actual signed center and branch factor are conjugate, with
no sign requirement on the real center coordinate. -/
theorem firstMode_signed_centers_reflect (a b : ℝ) :
    endpointPoint a b (-1) = conj (endpointPoint a b 1) ∧
    endpointFactor b (-1) = conj (endpointFactor b 1) := by
  constructor <;> apply Complex.ext <;>
    simp [endpointPoint, endpointFactor, Complex.conj_re, Complex.conj_im]

end
end Nuttall.DeficitII
