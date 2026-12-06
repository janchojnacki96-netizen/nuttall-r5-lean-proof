import Nuttall.WitnessNativeRank142SineWeights
import Nuttall.FourierExactPackedNodeWeight

namespace Nuttall

/-- Bring the certified fixed-point sine weights to the exact real
quadrature weight for the six-unit period and the rank-142 mesh. -/
theorem rank142NodeWeight_error {j : ℕ} (hj : j < 32768) :
    |(6/32768:ℝ)*(1+((rank142SineWeights[j]?.getD 0 : ℤ):ℝ)/(2:ℝ)^5000)/2 -
      (witnessNodeWeight 6 32768 (witnessDFTRoot 32768)
        (Finset.Ioo (-(16384:ℤ)) (16384:ℤ)) j).re| ≤
      (6/(2*32768):ℝ)*(42*((2:ℝ)^15)^3/(2:ℝ)^5000) := by
  let a := ((rank142SineWeights[j]?.getD 0 : ℤ):ℝ)/(2:ℝ)^5000
  let s := (radixDFT 32768 (witnessDFTRoot 32768) (packedOddSeed 32768) j).re
  have hw : (witnessNodeWeight 6 32768 (witnessDFTRoot 32768)
        (Finset.Ioo (-(16384:ℤ)) (16384:ℤ)) j).re =
      (6/(2*32768):ℝ)*(1+(2/Real.pi)*s) :=
    witnessNodeWeight_re_eq_exact_packed_fft (by norm_num : (0:ℝ) < 6)
      16384 (by decide) j
  change |(6/32768:ℝ)*(1+a)/2 - _| ≤ _
  rw [hw, show (6/32768:ℝ)*(1+a)/2 - (6/(2*32768):ℝ)*(1+(2/Real.pi)*s) =
    (6/(2*32768):ℝ)*(a-s*(2/Real.pi)) by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6/(2*32768))]
  exact mul_le_mul_of_nonneg_left (rank142SineWeights_error hj) (by norm_num)

#print axioms rank142NodeWeight_error

end Nuttall
