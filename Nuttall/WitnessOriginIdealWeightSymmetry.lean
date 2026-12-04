import Nuttall.FourierRadixTwoExact
import Nuttall.FourierRoundedOddSeed
import Mathlib.Analysis.Complex.Basic

namespace Nuttall

open scoped BigOperators

private theorem separateRoot_norm_one (n : ℕ) : ‖witnessDFTRoot n‖ = 1 := by
  unfold witnessDFTRoot
  rw [Complex.norm_exp]
  by_cases hn : n=0
  · simp [hn]
  · have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    have H : 2*(Real.pi:ℂ)*Complex.I/(n:ℂ) =
        (((2*Real.pi/(n:ℝ)):ℝ):ℂ)*Complex.I := by push_cast; field_simp [hnc]
    rw [H]
    simp [Complex.mul_re]

private theorem packedOddSeed_re_zero (N k : ℕ) : (packedOddSeed N k).re = 0 := by
  unfold packedOddSeed
  split <;> simp

theorem packedOddDFT_real_zero (N : ℕ) :
    (radixDFT N (witnessDFTRoot N) (packedOddSeed N) 0).re = 0 := by
  simp [radixDFT, Complex.re_sum, packedOddSeed_re_zero]

theorem packedOddDFT_real_reflect {N j : ℕ} (hN : N ≠ 0) (hj : j≤N) :
    (radixDFT N (witnessDFTRoot N) (packedOddSeed N) (N-j)).re =
      -(radixDFT N (witnessDFTRoot N) (packedOddSeed N) j).re := by
  let w := witnessDFTRoot N
  have hw : w ≠ 0 := by
    intro hz
    have H := separateRoot_norm_one N
    change ‖w‖ = 1 at H
    rw [hz,norm_zero] at H
    norm_num at H
  have hnorm : ‖w^j‖ = 1 := by simp [w, norm_pow, separateRoot_norm_one]
  have hroot : w^N=1 := (witnessDFTRoot_primitive N hN).pow_eq_one
  have hp : w^(N-j) = starRingEnd ℂ (w^j) := by
    rw [← Complex.inv_eq_conj hnorm]
    calc
      w^(N-j) = w^(N-j)*(w^j*(w^j)⁻¹) := by rw [mul_inv_cancel₀ (pow_ne_zero _ hw), mul_one]
      _ = w^N*(w^j)⁻¹ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
      _ = _ := by rw [hroot,one_mul]
  change (radixDFT N w (packedOddSeed N) (N-j)).re =
    -(radixDFT N w (packedOddSeed N) j).re
  simp only [radixDFT, Complex.re_sum, hp, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← map_pow (starRingEnd ℂ) (w^j) k]
  simp only [Complex.mul_re, packedOddSeed_re_zero, Complex.conj_im,
    zero_mul, zero_sub, mul_neg, neg_neg]

#print axioms packedOddDFT_real_zero
#print axioms packedOddDFT_real_reflect

end Nuttall
