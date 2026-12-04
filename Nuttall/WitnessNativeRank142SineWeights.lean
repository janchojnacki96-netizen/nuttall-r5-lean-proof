import Nuttall.WitnessNativeRank142RootEndpoints
import Nuttall.FourierRoundedSineWeights

namespace Nuttall

/-- Fixed-point sine weights computed from the independently checked roots. -/
def rank142SineWeights : Array ℤ :=
  roundedSineWeights ((2:ℤ)^5000)
    (fun l => rank142FourierRoots[l]?.getD ⟨0,0⟩) 15 rank142FourierMultiplier

private theorem rank142Scale_fine : 8*((2:ℝ)^15)^2 ≤ (2:ℝ)^5000 := by
  calc
    8*((2:ℝ)^15)^2 = (2:ℝ)^33 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)

private theorem rank142Multiplier_range :
    0 ≤ rank142FourierMultiplier ∧ rank142FourierMultiplier ≤ (2:ℤ)^5000 := by
  native_decide

/-- One normwise error bound for each of the 32768 computed sine weights. -/
theorem rank142SineWeights_error {j : ℕ} (hj : j < 32768) :
    |((rank142SineWeights[j]?.getD 0 : ℤ):ℝ)/(2:ℝ)^5000 -
      (radixDFT 32768 (witnessDFTRoot 32768) (packedOddSeed 32768) j).re *
      (2/Real.pi)| ≤ 42*((2:ℝ)^15)^3/(2:ℝ)^5000 := by
  have H := abs_roundedSineWeights_error (by positivity : 0 < (2:ℤ)^5000)
    (h:=15) (fun l => rank142FourierRoots[l]?.getD ⟨0,0⟩)
    (fun l hl => by
      simpa only [Int.cast_pow, Int.cast_ofNat] using rank142FourierRoot_all_error l hl)
    (by simpa only [Int.cast_pow, Int.cast_ofNat] using rank142Scale_fine)
    rank142FourierMultiplier rank142Multiplier_range
    (by simpa only [Int.cast_pow, Int.cast_ofNat] using rank142FourierMultiplier_error)
    (show j < 2^15 from hj)
  simpa only [rank142SineWeights, Int.cast_pow, Int.cast_ofNat,
    show (2:ℕ)^15 = 32768 by decide] using H

#print axioms rank142SineWeights_error

end Nuttall
