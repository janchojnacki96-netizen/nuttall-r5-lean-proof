import Nuttall.DeficitILensCommonCollar
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Nuttall.DeficitI.LensCommonCollar
open Complex Metric Set

/-- The literal scaled Airy coordinate is quantitatively nonzero and
comparable from below to physical distance. This uses the inverse chart
distortion on the actual same model point, not analyticity across K. -/
theorem Chart.physical_airy_norm_lower
    {Q : Scales} {A : ℂ} {F FPrime FSecond Z ZPrime : ℂ → ℂ} {σ : ℝ}
    (D : Chart Q A F FPrime FSecond Z ZPrime σ)
    {w : ℂ} (hw : w ∈ closedBall A Q.R) (hF : F w ∈ closedBall (0 : ℂ) Q.S)
    (hq : ℕ) (hqpos : 0 < hq) :
    (Real.rpow (hq:ℝ) (2/3:ℝ) / Q.V) * ‖w-A‖ ≤
      ‖(Real.rpow (hq:ℝ) (2/3:ℝ) : ℂ) * F w‖ := by
  have h0 : (0 : ℂ) ∈ closedBall 0 Q.S :=
    mem_closedBall_self (le_of_lt (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)))
  have hdist := D.distortion 0 h0 (F w) hF
  rw [D.zero, D.left w hw hF, sub_zero] at hdist
  have hv : ‖w-A‖ / Q.V ≤ ‖F w‖ :=
    (div_le_iff₀ Q.V_pos).mpr (by simpa only [mul_comm] using hdist)
  have hq' : 0 < (hq:ℝ) := by exact_mod_cast hqpos
  have hscale : 0 ≤ Real.rpow (hq:ℝ) (2/3:ℝ) := (Real.rpow_pos_of_pos hq' _).le
  rw [Complex.norm_mul,Complex.norm_of_nonneg hscale]
  calc
    Real.rpow (hq:ℝ) (2/3:ℝ) / Q.V * ‖w-A‖ =
        Real.rpow (hq:ℝ) (2/3:ℝ) * (‖w-A‖ / Q.V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv hscale

end Nuttall.DeficitI.LensCommonCollar

#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.physical_airy_norm_lower
