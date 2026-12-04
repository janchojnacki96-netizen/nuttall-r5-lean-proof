import Nuttall.WitnessNativeOriginPropagation
import Nuttall.WitnessNativePositiveVector
import Mathlib.Algebra.BigOperators.Field

namespace Nuttall

open scoped BigOperators

/-- The unpaired origin contributes half its mass and has no higher
coefficient. The integer halving costs at most one fixed-point unit. -/
theorem witnessNativeOriginNode_zero_error {D den mass weight : ℤ}
    (hD : 0 < D) {M eM : ℝ} (hm : |(mass:ℝ)/(D:ℝ)-M| ≤ eM) (s : ℕ) :
    |(witnessNativeOriginNode D den mass weight 0 s:ℝ)/(D:ℝ) -
        (if s=0 then M/2 else 0)| ≤ 1/(D:ℝ)+eM/2 := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have he : 0 ≤ eM := (abs_nonneg _).trans hm
  by_cases hs : s=0
  · subst s
    simp only [witnessNativeOriginNode, witnessNativeNodeFromSeeds, ite_true]
    have H : |((mass/2:ℤ):ℝ)/(D:ℝ)-((mass:ℝ)/(D:ℝ))/2| ≤ 1/(D:ℝ) := by
      simpa [div_eq_mul_inv] using
        witnessGrid_ratio_round_error (v:=mass) (a:=1) (b:=2) hD (by decide)
    refine (abs_sub_le (((mass/2:ℤ):ℝ)/(D:ℝ)) (((mass:ℝ)/(D:ℝ))/2) (M/2)).trans ?_
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_le_add H (div_le_div_of_nonneg_right hm (by norm_num))
  · simpa [witnessNativeOriginNode, witnessNativeNodeFromSeeds, hs] using
      (show 0 ≤ 1/(D:ℝ)+eM/2 by positivity)

/-- Sum certified per-node errors in the native execution order. This
connects the executable array to a real mesh sum, without making any
claim yet about closeness of that sum to the continuous moment. -/
theorem witnessNativeOriginVector_error {D den : ℤ} {N count s : ℕ}
    (mass weight : Array ℤ) (hs : s<count) (G B : ℕ → ℝ)
    (h : ∀ j ∈ Finset.range (N/2),
      |(witnessNativeOriginNode D den (mass[j]?.getD 0) (weight[j]?.getD 0) j s:ℝ) /
          (D:ℝ) - G j| ≤ B j) :
    |(((witnessNativeOriginVector D den N count mass weight)[s]?.getD 0:ℤ):ℝ) /
        (D:ℝ) - ∑ j ∈ Finset.range (N/2), G j| ≤
      ∑ j ∈ Finset.range (N/2), B j := by
  rw [witnessNativeOriginVector_eq_sum _ _ _ _ _ _ _ hs, witnessNativePositiveSum,
    Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum h)

#print axioms witnessNativeOriginNode_zero_error
#print axioms witnessNativeOriginVector_error

end Nuttall
