import Nuttall.FourierRadixTwoExact
import Nuttall.FourierRoundedOddSeed
import Mathlib.Analysis.Real.Pi.Bounds

namespace Nuttall

open scoped BigOperators

private theorem witnessDFTRoot_norm_one (n : ℕ) : ‖witnessDFTRoot n‖ = 1 := by
  unfold witnessDFTRoot
  rw [Complex.norm_exp]
  by_cases hn : n=0
  · simp [hn]
  · have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    have H : 2*(Real.pi:ℂ)*Complex.I/(n:ℂ) =
        (((2*Real.pi/(n:ℝ)):ℝ):ℂ)*Complex.I := by push_cast; field_simp [hnc]
    rw [H]
    simp [Complex.mul_re]

/-- Crude bound suffices for the arithmetic (not analytic) origin budget.
It does not rely on any monotonicity of the oscillatory finite kernel. -/
theorem witnessNativeOriginIdealWeight_abs_le (N j : ℕ) :
    |(radixDFT N (witnessDFTRoot N) (packedOddSeed N) j).re * (2/Real.pi)| ≤ 2*(N:ℝ) := by
  have H : ‖radixDFT N (witnessDFTRoot N) (packedOddSeed N) j‖ ≤ (N:ℝ) := by
    unfold radixDFT
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range N, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        simpa only [norm_mul, norm_pow, witnessDFTRoot_norm_one, one_pow, mul_one]
          using norm_packedOddSeed_le N k
      _ = _ := by simp
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2/Real.pi:ℝ))]
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hfac : (2/Real.pi:ℝ) ≤ 2 := div_le_self (by norm_num) hpi
  exact (mul_le_mul ((Complex.abs_re_le_norm _).trans H) hfac (by positivity) (by positivity)).trans_eq
    (mul_comm _ _)

#print axioms witnessNativeOriginIdealWeight_abs_le

end Nuttall
