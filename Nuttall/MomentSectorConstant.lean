import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

namespace Nuttall

open scoped BigOperators

/-- Rational upper bound on the logarithm in the sector calculation. The
finite comparison is an exact rational test, not a floating-point estimate. -/
theorem momentSector_log_cutoff_lt :
    Real.log 3000175332800 < (2872969184715553:ℝ)/100000000000000 := by
  let L : ℚ := 2872969184715553 / 100000000000000
  have hQ : (3000175332800:ℚ) < ∑ j ∈ Finset.range 80, L^j/(j.factorial:ℚ) := by
    native_decide
  let l : ℝ := (2872969184715553:ℝ)/100000000000000
  have hl : (L:ℝ) = l := by norm_num [L,l]
  have hR : (3000175332800:ℝ) < ∑ j ∈ Finset.range 80, l^j/(j.factorial:ℝ) := by
    have hCast : ((3000175332800 : ℚ) : ℝ) <
        ((∑ j ∈ Finset.range 80, L^j/(j.factorial:ℚ) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hQ
    rw [Rat.cast_sum] at hCast
    simp only [Rat.cast_div,Rat.cast_natCast] at hCast
    push_cast at hCast
    simpa only [hl] using hCast
  have he : (3000175332800:ℝ) < Real.exp l :=
    hR.trans_le (Real.sum_le_exp_of_nonneg (by dsimp [l]; positivity) 80)
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 3000175332800) he
  rwa [Real.log_exp] at h

/-- Numeric sector endpoint from the preprint. This does not assume or
formalize a claim about the locations of the zeros. -/
theorem momentSector_angle_endpoint (r : ℕ) (hr : r ≤ 9561277002984) :
    ((r:ℝ)+1) *
      ((1-2/((612:ℝ)/125*Real.log 3000175332800))/3000175332800) < Real.pi := by
  let T : ℝ := 3000175332800
  let L : ℝ := (2872969184715553:ℝ)/100000000000000
  let c : ℝ := (612:ℝ)/125
  have hT : 0 < T := by norm_num [T]
  have hc : 0 < c := by norm_num [c]
  have hlog : 0 < Real.log T := Real.log_pos (by norm_num [T])
  have hlogL : Real.log T ≤ L := momentSector_log_cutoff_lt.le
  have hclog : 0 < c*Real.log T := mul_pos hc hlog
  have hCL : c*Real.log T ≤ c*L := mul_le_mul_of_nonneg_left hlogL hc.le
  have hfrac : 2/(c*L) ≤ 2/(c*Real.log T) :=
    div_le_div_of_nonneg_left (by norm_num) hclog hCL
  have hz : (2:ℝ) ≤ c*Real.log T := by
    have H := Real.one_sub_inv_le_log_of_pos hT
    dsimp [T] at H
    dsimp [c,T]
    norm_num at H
    linarith
  have hAngle : 0 ≤ (1-2/(c*Real.log T))/T := div_nonneg
    (sub_nonneg.mpr ((div_le_iff₀ hclog).2 (by simpa using hz))) hT.le
  have hr' : (r:ℝ) ≤ 9561277002984 := by exact_mod_cast hr
  change ((r:ℝ)+1) * ((1-2/(c*Real.log T))/T) < Real.pi
  calc
    _ ≤ (9561277002984+1:ℝ)*((1-2/(c*Real.log T))/T) :=
      mul_le_mul_of_nonneg_right (by linarith) hAngle
    _ ≤ (9561277002984+1:ℝ)*((1-2/(c*L))/T) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith) hT.le) (by norm_num)
    _ < 3.14159265358979323846 := by norm_num [T,c,L]
    _ < Real.pi := Real.pi_gt_d20

#print axioms momentSector_angle_endpoint

end Nuttall
