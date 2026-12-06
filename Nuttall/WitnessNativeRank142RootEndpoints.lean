import Nuttall.WitnessNativeRank142RootSound

namespace Nuttall

open Complex

private abbrev d : ℤ := (2:ℤ)^5000
private abbrev sample (l : ℕ) := rank142FourierRoots[l]?.getD ⟨0,0⟩

private theorem d_re_ne : (d:ℝ) ≠ 0 := by
  push_cast
  positivity

private theorem rank142Root_zero :
    (sample 0).decode d = witnessDFTRoot (2^0) := by
  have ha : (sample 0).re = d ∧ (sample 0).im = 0 := by native_decide
  have hw : witnessDFTRoot (2^0) = 1 := by
    simpa [witnessDFTRoot] using exp_two_pi_mul_I
  rw [hw]
  apply Complex.ext <;> simp [FourierGridPair.decode, ha.1, ha.2, d_re_ne]

private theorem rank142Root_one :
    (sample 1).decode d = witnessDFTRoot (2^1) := by
  have ha : (sample 1).re = -d ∧ (sample 1).im = 0 := by native_decide
  have hw : witnessDFTRoot (2^1) = -1 := by
    unfold witnessDFTRoot
    convert exp_pi_mul_I using 2 <;> push_cast <;> ring
  rw [hw]
  apply Complex.ext <;> simp [FourierGridPair.decode, ha.1, ha.2, d_re_ne, neg_div]

private theorem rank142Root_two :
    (sample 2).decode d = witnessDFTRoot (2^2) := by
  have ha : (sample 2).re = 0 ∧ (sample 2).im = d := by native_decide
  have hw : witnessDFTRoot (2^2) = I := by
    unfold witnessDFTRoot
    convert exp_pi_div_two_mul_I using 2 <;> push_cast <;> ring
  rw [hw]
  apply Complex.ext <;> simp [FourierGridPair.decode, ha.1, ha.2, d_re_ne]

/-- Every FFT layer, including the first three exact roots, lies in the
same two-grid-unit radius. -/
theorem rank142FourierRoot_all_error (l : ℕ) (hl : l ≤ 15) :
    ‖(sample l).decode d - witnessDFTRoot (2^l)‖ ≤ 2/(2:ℝ)^5000 := by
  by_cases hh : 3 ≤ l
  · exact rank142FourierRoot_error hh hl
  have hs : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hs with rfl | rfl | rfl
  · rw [rank142Root_zero, sub_self, norm_zero]; positivity
  · rw [rank142Root_one, sub_self, norm_zero]; positivity
  · rw [rank142Root_two, sub_self, norm_zero]; positivity

#print axioms rank142FourierRoot_all_error

end Nuttall
