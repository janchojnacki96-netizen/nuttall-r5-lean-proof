import Nuttall.WitnessTailScalarBound
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open private exp_twelve_lower from Nuttall.WitnessTailScalarBound

/-- On the nonnegative real part of the quarter-height strip the common
Gaussian scalar is at most one, including at the origin. -/
theorem witness_strip_exponent_nonpos {v : ℝ} (hv : 0 ≤ v) :
    v - Real.pi * Real.exp (4*v)/4 ≤ 0 := by
  have he := Real.add_one_le_exp (4*v)
  have he' : (0:ℝ) ≤ Real.exp (4*v) := (Real.exp_pos _).le
  have hp := mul_le_mul_of_nonneg_right Real.pi_gt_three.le he'
  linarith only [he,hp,hv]

/-- Reducing the real-part bound on the Gaussian argument by another
factor of two still leaves the entire moment envelope integrable at
the witness line. The constants match the finite range L≤256. -/
theorem witness_strip_tail_exponent {L v : ℝ} (hL : L ≤ 256) (hv : 3 ≤ v) :
    v+L*v-Real.pi*Real.exp (4*v)/4 ≤ -60000-v := by
  have hD : (100000:ℝ) ≤ Real.pi*Real.exp 12/4 := by
    have H := mul_le_mul Real.pi_gt_three.le exp_twelve_lower
      (by norm_num : (0:ℝ) ≤ 140000) Real.pi_pos.le
    linarith only [H]
  have hE : Real.exp 12*Real.exp (4*(v-3)) = Real.exp (4*v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hg : (100000:ℝ)*(1+4*(v-3)) ≤ Real.pi*Real.exp (4*v)/4 := by
    calc
      _ ≤ 100000*Real.exp (4*(v-3)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [add_comm] using Real.add_one_le_exp (4*(v-3))
      _ ≤ (Real.pi*Real.exp 12/4)*Real.exp (4*(v-3)) :=
        mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
      _ = Real.pi*(Real.exp 12*Real.exp (4*(v-3)))/4 := by ring
      _ = _ := by rw [hE]
  have hLv := mul_le_mul_of_nonneg_right hL (show 0 ≤ v by linarith only [hv])
  linarith only [hg,hLv,hv]

#print axioms witness_strip_exponent_nonpos
#print axioms witness_strip_tail_exponent

end Nuttall
