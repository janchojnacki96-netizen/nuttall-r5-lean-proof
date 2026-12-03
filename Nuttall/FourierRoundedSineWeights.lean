import Nuttall.FourierRoundedRadixVector
import Nuttall.FourierRoundedOddWeightError
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open private gridZero from Nuttall.FourierRoundedRadixVector
open private abs_grid_division_error from Nuttall.FourierRoundedProduct
open private norm_witnessDFTRoot norm_radixDFT_le_length from Nuttall.FourierRoundedRadixTwo

/-- Sine weights on the integer grid, including the final downward
division after multiplication by the gridded approximation to 2/π. -/
def roundedSineWeights (d : ℤ) (roots : ℕ → FourierGridPair) (h : ℕ)
    (multiplier : ℤ) : Array ℤ :=
  let v := roundedRadixVector d roots h (packedOddSeedGrid d (2^h))
  v.map fun p => p.re * multiplier / d

theorem abs_roundedSineWeights_error {d : ℤ} (hd : 0 < d) {h : ℕ}
    (root : ℕ → FourierGridPair)
    (hroot : ∀ l ≤ h, ‖(root l).decode d-witnessDFTRoot (2^l)‖ ≤ 2/(d:ℝ))
    (hFine : 8*((2:ℝ)^h)^2 ≤ (d:ℝ)) (m : ℤ) (hm : 0 ≤ m ∧ m ≤ d)
    (hmπ : |(m:ℝ)/(d:ℝ)-2/Real.pi| ≤ 1/(d:ℝ)) {j : ℕ} (hj : j<2^h) :
    |((roundedSineWeights d root h m)[j]?.getD 0:ℤ)/(d:ℝ) -
        (radixDFT (2^h) (witnessDFTRoot (2^h)) (packedOddSeed (2^h)) j).re*(2/Real.pi)| ≤
      42*((2:ℝ)^h)^3/(d:ℝ) := by
  let N := (2:ℝ)^h
  let v := roundedRadixVector d root h (packedOddSeedGrid d (2^h))
  let p := roundedRadixDFT d root h (packedOddSeedGrid d (2^h)) j
  let z := radixDFT (2^h) (witnessDFTRoot (2^h)) (packedOddSeed (2^h)) j
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hv : v[j]?.getD gridZero = p :=
    roundedRadixVector_get d root h j (packedOddSeedGrid d (2^h)) hj
  have hvsize : v.size = 2^h := by
    cases h <;> simp [v,roundedRadixVector]
  have hjv : j < v.size := by simpa only [hvsize] using hj
  have hev : v[j] = p := by
    rw [Array.getElem?_eq_getElem hjv] at hv
    exact hv
  have hgr : (roundedSineWeights d root h m)[j]?.getD 0 = p.re*m/d := by
    change (v.map fun u => u.re*m/d)[j]?.getD 0 = _
    rw [Array.getElem?_map,Array.getElem?_eq_getElem hjv,hev] <;> rfl
  have hz : |z.re| ≤ N := by
    refine (Complex.abs_re_le_norm z).trans ?_
    have H := norm_radixDFT_le_length (n:=2^h) (norm_witnessDFTRoot (2^h))
      (packedOddSeed (2^h)) (fun k _ => norm_packedOddSeed_le (2^h) k) j
    simpa only [z,N,Nat.cast_pow,Nat.cast_ofNat] using H
  have hFFT : |(p.decode d).re-z.re| ≤ 40*N^3/(d:ℝ) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (norm_roundedOddFFT_le hd root hroot hFine hj)
  have hmr : |(m:ℝ)/(d:ℝ)| ≤ 1 := by
    have hm₀ : 0 ≤ (m:ℝ) := by exact_mod_cast hm.1
    rw [abs_of_nonneg (div_nonneg hm₀ hdR.le)]
    exact (div_le_iff₀ hdR).mpr (by simpa using (show (m:ℝ) ≤ (d:ℝ) by exact_mod_cast hm.2))
  have hlocal : |((p.re*m/d:ℤ):ℝ)/(d:ℝ)-((p.decode d).re*((m:ℝ)/(d:ℝ)))| ≤
      1/(d:ℝ) := by
    have H := abs_grid_division_error (p.re*m) d hd
    have he : (((p.re*m:ℤ):ℝ)/(d:ℝ)^2) = (p.decode d).re*((m:ℝ)/(d:ℝ)) := by
      change ((p.re*m:ℤ):ℝ)/(d:ℝ)^2 = (p.re:ℝ)/(d:ℝ)*((m:ℝ)/(d:ℝ))
      rw [Int.cast_mul]
      field_simp [hdR.ne'] <;> ring
    rwa [he] at H
  rw [hgr]
  exact abs_rounded_sineWeight_le (one_le_pow₀ (by norm_num)) hdR hz hFFT hmr hmπ hlocal

#print axioms abs_roundedSineWeights_error

end Nuttall
