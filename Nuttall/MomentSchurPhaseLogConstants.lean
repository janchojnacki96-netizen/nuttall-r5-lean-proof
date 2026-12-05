import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

private def phaseExpTaylor (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 16, x^j/(j.factorial:ℚ)

private def phaseExpBelow (x : ℚ) : ℚ :=
  (phaseExpTaylor (x/32))^32

private def phaseExpAbove (x : ℚ) : ℚ :=
  let y := x/32
  (phaseExpTaylor y+y^16*17/((Nat.factorial 16:ℚ)*16))^32

private theorem phaseExpTaylor_cast (x : ℚ) :
    (phaseExpTaylor x:ℝ) = ∑ j ∈ Finset.range 16, (x:ℝ)^j/(j.factorial:ℝ) := by
  simp [phaseExpTaylor, Rat.cast_sum]

private theorem phaseExpBelow_sound (x : ℚ) (hx : 0 ≤ x) :
    (phaseExpBelow x:ℝ) ≤ Real.exp (x:ℝ) := by
  let y : ℝ := (x:ℝ)/32
  have hy : 0 ≤ y := div_nonneg (by exact_mod_cast hx) (by norm_num)
  have he : Real.exp (x:ℝ) = Real.exp y^32 := by
    conv_lhs => rw [show (x:ℝ) = (32:ℕ)*y by dsimp [y]; ring]
    exact Real.exp_nat_mul y 32
  rw [phaseExpBelow, Rat.cast_pow, phaseExpTaylor_cast, he, Rat.cast_div]
  push_cast
  change (∑ j ∈ Finset.range 16, y^j/(j.factorial:ℝ))^32 ≤ Real.exp y^32
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
    (Real.sum_le_exp_of_nonneg hy 16) 32

private theorem phaseExpAbove_sound (x : ℚ) (hx : 0 ≤ x) (h32 : x ≤ 32) :
    Real.exp (x:ℝ) ≤ (phaseExpAbove x:ℝ) := by
  let y : ℝ := (x:ℝ)/32
  have hy : 0 ≤ y := div_nonneg (by exact_mod_cast hx) (by norm_num)
  have hy1 : y ≤ 1 := by
    have H : (x:ℝ) ≤ 32 := by exact_mod_cast h32
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<32)).mpr (by simpa using H)
  have he : Real.exp (x:ℝ) = Real.exp y^32 := by
    conv_lhs => rw [show (x:ℝ) = (32:ℕ)*y by dsimp [y]; ring]
    exact Real.exp_nat_mul y 32
  rw [phaseExpAbove, Rat.cast_pow, Rat.cast_add, phaseExpTaylor_cast, he]
  push_cast
  change Real.exp y^32 ≤
    ((∑ j ∈ Finset.range 16, y^j/(j.factorial:ℝ))+y^16*17/((Nat.factorial 16:ℝ)*16))^32
  have H := pow_le_pow_left₀ (Real.exp_pos y).le
    (Real.exp_bound' hy hy1 (n:=16) (by decide)) 32
  norm_num only [Nat.cast_ofNat, show (16:ℝ)+1=17 by norm_num] at H
  rw [show (Nat.factorial 16:ℝ)*16=334764638208000 by norm_num]
  exact H

private theorem phase_log_upper (x b : ℚ) (h : x < phaseExpBelow b)
    (hx : 0 < x) (hb : 0 ≤ b) : Real.log (x:ℝ) < (b:ℝ) := by
  exact (Real.log_lt_iff_lt_exp (by exact_mod_cast hx)).mpr
    ((Rat.cast_lt.mpr h).trans_le (phaseExpBelow_sound b hb))

private theorem phase_log_lower (b x : ℚ) (h : phaseExpAbove b < x)
    (hx : 0 < x) (hb : 0 ≤ b) (h32 : b ≤ 32) : (b:ℝ) < Real.log (x:ℝ) := by
  exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hx)).mpr
    ((phaseExpAbove_sound b hb h32).trans_lt (Rat.cast_lt.mpr h))

/-- Exact rational comparisons, evaluated together in one native certificate. -/
private theorem phaseLogRationalChecks :
    phaseExpAbove 28.72963 < 3000000000000 ∧
    (3000000000000:ℚ) < phaseExpBelow 28.72964 ∧
    (32400000000:ℚ) < phaseExpBelow 25 ∧
    phaseExpAbove 22.3635 < (32400000000/(2*3.14159265358979323847):ℚ) ∧
    (32400000000/(2*3.14159265358979323846):ℚ) < phaseExpBelow 22.3636 ∧
    (3000000000000/(2*3.14159265358979323846):ℚ) < phaseExpBelow 26.8918 := by
  native_decide

theorem phase_log_T_bounds :
    (28.72963:ℝ) < Real.log 3000000000000 ∧ Real.log 3000000000000 < 28.72964 := by
  constructor
  · have H := phase_log_lower 28.72963 3000000000000 phaseLogRationalChecks.1
      (by norm_num) (by norm_num) (by norm_num)
    push_cast at H
    exact H
  · have H := phase_log_upper 3000000000000 28.72964 phaseLogRationalChecks.2.1
      (by norm_num) (by norm_num)
    push_cast at H
    exact H

theorem phase_log_U_lt_25 : Real.log 32400000000 < 25 := by
  have H := phase_log_upper 32400000000 25 phaseLogRationalChecks.2.2.1 (by norm_num) (by norm_num)
  exact_mod_cast H

theorem phase_log_U_div_two_pi_bounds :
    (22.3635:ℝ) < Real.log (32400000000/(2*Real.pi)) ∧
      Real.log (32400000000/(2*Real.pi)) < 22.3636 := by
  have hpi : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  constructor
  · have H := phase_log_lower 22.3635 (32400000000/(2*3.14159265358979323847))
      phaseLogRationalChecks.2.2.2.1 (by norm_num) (by norm_num) (by norm_num)
    push_cast at H
    refine H.trans_le (Real.log_le_log (by norm_num) ?_)
    exact div_le_div_of_nonneg_left (by norm_num) hpi (by linarith [Real.pi_lt_d20])
  · have H := phase_log_upper (32400000000/(2*3.14159265358979323846)) 22.3636
      phaseLogRationalChecks.2.2.2.2.1 (by norm_num) (by norm_num)
    push_cast at H
    refine (Real.log_le_log (div_pos (by norm_num) hpi) ?_).trans_lt H
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d20])

theorem phase_log_T_div_two_pi_lt : Real.log (3000000000000/(2*Real.pi)) < 26.8918 := by
  have hpi : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have H := phase_log_upper (3000000000000/(2*3.14159265358979323846)) 26.8918
    phaseLogRationalChecks.2.2.2.2.2 (by norm_num) (by norm_num)
  push_cast at H
  refine (Real.log_le_log (div_pos (by norm_num) hpi) ?_).trans_lt H
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d20])

#print axioms phase_log_T_bounds
#print axioms phase_log_U_div_two_pi_bounds
#print axioms phase_log_T_div_two_pi_lt

end Nuttall
