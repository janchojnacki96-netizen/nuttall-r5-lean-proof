import Nuttall.DeficitIIFirstModePhysicalCDKernelDiskError
import Nuttall.DeficitIIRemainderAsymptotics
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Metric Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open scoped Matrix
noncomputable section
set_option autoImplicit false

/-- The factor from Cauchy's derivative estimate costs only powers
of the inverse disk radius. A uniform log-type cap on the three
inputs retains the actual q⁻¹ rate for all four kernel entries. -/
theorem c201_stopped_disk_kernel_error_budget
    {q r C δ P : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hP : 1 ≤ P) (hC : 0 ≤ C) (hCP : C ≤ P)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδP : δ ≤ P/q) (hrP : r⁻¹ ≤ P) :
    let η := 2*δ*C
    let W := C+η
    4*(max W (W/r))*(max η (η/r)) ≤ 24*P^5/q := by
  intro η W
  have hp0 : 0 ≤ P := zero_le_one.trans hP
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hW : 0 ≤ W := add_nonneg hC hη
  have hη' : η ≤ 2*P^2/q := by
    calc
      η ≤ 2*(P/q)*P := mul_le_mul
        (mul_le_mul_of_nonneg_left hδP (by norm_num)) hCP hC (by positivity)
      _ = 2*P^2/q := by ring
  have hW' : W ≤ 3*P := by
    dsimp [W,η]
    have h := mul_le_mul_of_nonneg_right hδ1 hC
    nlinarith only [h,hCP]
  have hWP : max W (W/r) ≤ 3*P^2 := by
    apply max_le
    · exact hW'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hP hp0])
    · rw [div_eq_mul_inv]
      exact (mul_le_mul hW' hrP (inv_nonneg.mpr hr.le) (by positivity)).trans_eq (by ring)
  have hηP : max η (η/r) ≤ 2*P^3/q := by
    apply max_le
    · apply hη'.trans
      apply (div_le_div_iff_of_pos_right hq).2
      have hh := mul_le_mul_of_nonneg_right hP (pow_nonneg hp0 2)
      nlinarith only [hh]
    · rw [div_eq_mul_inv]
      exact (mul_le_mul hη' hrP (inv_nonneg.mpr hr.le) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ (4*(3*P^2))*(2*P^3/q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hWP (by norm_num)) hηP
        (le_trans hη (le_max_left _ _)) (by positivity)
    _ = _ := by ring

end
end Nuttall.DeficitII
