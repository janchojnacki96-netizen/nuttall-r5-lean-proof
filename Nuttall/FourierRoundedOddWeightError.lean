import Nuttall.FourierRoundedRadixTwo
import Nuttall.FourierRoundedOddSeed
import Nuttall.FourierRoundedTightStageBudget
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open private norm_witnessDFTRoot norm_radixDFT_le_length from Nuttall.FourierRoundedRadixTwo

/-- All packed odd-frequency input coordinates are now supplied by the
exact floor-division replay, rather than a standalone seed hypothesis. -/
theorem norm_roundedOddFFT_le {d : ℤ} (hd : 0 < d) {H : ℕ}
    (root : ℕ → FourierGridPair)
    (hroot : ∀ h ≤ H, ‖(root h).decode d-witnessDFTRoot (2^h)‖ ≤ 2/(d:ℝ))
    (hFine : 8*((2:ℝ)^H)^2 ≤ (d:ℝ)) {j : ℕ} (hj : j<2^H) :
    ‖(roundedRadixDFT d root H (packedOddSeedGrid d (2^H)) j).decode d -
      radixDFT (2^H) (witnessDFTRoot (2^H)) (packedOddSeed (2^H)) j‖ ≤
      40*((2:ℝ)^H)^3/(d:ℝ) := by
  let N := (2:ℝ)^H
  let E := fourierTightStageBudget N (d:ℝ)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hN2 : N ≤ N^2 := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ N)
  have hFineN : 8*N^2 ≤ (d:ℝ) := hFine
  have hsmall : N*(2/(d:ℝ)) ≤ 1/2 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hdR).mpr (by linarith only [hFineN,hN2,hN])
  have hseed : 1/(d:ℝ) ≤ E 0 := by
    rw [show E 0 = (8*N^2+2)/(d:ℝ) from fourierTightStageBudget_zero ..]
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg N]) hdR.le
  refine (norm_roundedRadixDFT_le hd root hroot ?_ E ?_ H le_rfl _ _ ?_ ?_ j hj).trans ?_
  · simpa only [Nat.cast_pow,Nat.cast_ofNat,N] using hsmall
  · intro h _
    simpa only [Nat.cast_pow,Nat.cast_ofNat,N,E] using
      fourierTightStageBudget_step (N:=N) (show 0≤N by positivity) hdR h
  · exact fun k _ => norm_packedOddSeed_le (2^H) k
  · exact fun k _ => (norm_packedOddSeedGrid_sub_le hd (2^H) k).trans hseed
  · exact fourierTightStageBudget_final hdR H hFine

/-- Turning the real FFT output into the half-period sine weight uses
one additional grid multiplication. Its multiplier is 2/π and is not
a normalization by the transform length N. -/
theorem abs_rounded_sineWeight_le {N d x xh a ah yh : ℝ} (hN : 1 ≤ N) (hd : 0 < d)
    (hx : |x| ≤ N) (hxh : |xh-x| ≤ 40*N^3/d)
    (hah : |ah| ≤ 1) (ha : |ah-a| ≤ 1/d)
    (hy : |yh-xh*ah| ≤ 1/d) :
    |yh-x*a| ≤ 42*N^3/d := by
  rw [show yh-x*a = (yh-xh*ah)+(ah*(xh-x)+x*(ah-a)) by ring]
  refine (abs_add_le ..).trans ?_
  refine (add_le_add hy (abs_add_le ..)).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul hah hxh (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have h₂ := mul_le_mul hx ha (abs_nonneg _) (by positivity : 0≤N)
  have hn3 : 1 ≤ N^3 := one_le_pow₀ hN
  have hn : N ≤ N^3 := by
    have H := mul_le_mul_of_nonneg_right (one_le_pow₀ hN (n:=2)) (show 0≤N by positivity)
    nlinarith only [H]
  have hd₁ := div_le_div_of_nonneg_right hn3 hd.le
  have hd₂ := div_le_div_of_nonneg_right hn hd.le
  have h₂' : N*(1/d) ≤ N^3/d := by simpa only [← mul_div_assoc,mul_one] using hd₂
  have he : 42*N^3/d = 40*N^3/d+N^3/d+N^3/d := by ring
  linarith only [h₁,h₂,hd₁,h₂',he]

#print axioms norm_roundedOddFFT_le
#print axioms abs_rounded_sineWeight_le

end Nuttall
