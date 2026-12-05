import Nuttall.FourierExactPackedNodePair
import Nuttall.FourierRadixTwoExact
import Nuttall.FourierFiniteBandPairs
import Nuttall.FourierNaturalIndexPairs
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Int.Interval
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open scoped BigOperators

open private packedOddActive packedOddIndex from Nuttall.FourierRoundedOddSeed

private def positiveFourierIndex : ℕ ↪ ℤ :=
  ⟨fun j => (j:ℤ)+1, by
    intro a b h
    change (a:ℤ)+1=(b:ℤ)+1 at h
    omega⟩

private theorem positiveFourierIndex_map (m : ℕ) :
    (Finset.range (m-1)).map positiveFourierIndex = Finset.Ioo (0:ℤ) (m:ℤ) := by
  ext k
  simp only [Finset.mem_map,Finset.mem_range,Finset.mem_Ioo]
  constructor
  · rintro ⟨j,hj,hjk⟩
    change (j:ℤ)+1 = k at hjk
    omega
  · rintro ⟨hk,hm⟩
    refine ⟨k.toNat-1, by omega, ?_⟩
    change (((k.toNat-1:ℕ):ℤ)+1) = k
    omega

/-- The complete exact real quadrature weight, including the constant
mode, is the normalized real transform of the packed antisymmetric
array. Both even frequency pairs and the Nyquist endpoint vanish. -/
theorem witnessNodeWeight_re_eq_exact_packed_fft
    {T : ℝ} (hT : 0 < T) (m : ℕ) (hm : 0<m) (j : ℕ) :
    (witnessNodeWeight T (2*m) (witnessDFTRoot (2*m))
      (Finset.Ioo (-(m:ℤ)) (m:ℤ)) j).re =
      T/(2*((2*m:ℕ):ℝ)) * (1+(2/Real.pi)*
        (radixDFT (2*m) (witnessDFTRoot (2*m)) (packedOddSeed (2*m)) j).re) := by
  let w := witnessDFTRoot (2*m)
  let f (k : ℤ) := fourierHalfWeight T k*(w^(-k))^j
  let a (k : ℕ) := packedOddSeed (2*m) k*(w^j)^k
  have hp0 : a 0 = 0 := by simp [a,packedOddSeed,packedOddActive,packedOddIndex]
  have hpm : a m = 0 := by
    have H : (2*m)/2=m := by omega
    have H' : 2*m-m=m := by omega
    simp [a,packedOddSeed,packedOddActive,packedOddIndex,H,H']
  have hpairs (k : ℕ) (hk : 0<k) (hk' : k<m) :
      (f (k:ℤ)+f (-(k:ℤ))).re = T/2*(2/Real.pi)*(a k+a (2*m-k)).re := by
    rcases Nat.even_or_odd k with he|ho
    · have hK : k%2=0 := Nat.even_iff.mp he
      have hez : Even (k:ℤ) := by exact_mod_cast he
      have hkz : (k:ℤ) ≠ 0 := by exact_mod_cast hk.ne'
      have hkm : k ≤ 2*m-k := by omega
      have hmk : 2*m-(2*m-k)=k := by omega
      have hz₁ : packedOddSeed (2*m) k = 0 := by
        simp [packedOddSeed,packedOddActive,packedOddIndex,Nat.min_eq_left hkm,hK]
      have hz₂ : packedOddSeed (2*m) (2*m-k) = 0 := by
        simp [packedOddSeed,packedOddActive,packedOddIndex,hmk,Nat.min_eq_right hkm,hK]
      simp only [f,a,fourierHalfWeight_eq_zero_of_even hT hkz hez,
        fourierHalfWeight_eq_zero_of_even hT (neg_ne_zero.mpr hkz) hez.neg,
        hz₁,hz₂,zero_mul,add_zero,Complex.zero_re,mul_zero]
    · simpa only [f,a,w,neg_neg] using
        fourierHalfWeight_pair_eq_packed_seed hT hk hk' (Nat.odd_iff.mp ho) j
  have hrad : (radixDFT (2*m) w (packedOddSeed (2*m)) j).re =
      ∑ k ∈ Finset.range (m-1), (a (k+1)+a (2*m-(k+1))).re := by
    change (∑ k ∈ Finset.range (2*m), a k).re = _
    rw [sum_circular_index_pairs m hm a,hp0,hpm]
    simpa only [add_zero,zero_add] using Complex.re_sum (s:=Finset.range (m-1))
      (fun k => a (k+1)+a (2*m-(k+1)))
  have hsum : (∑ k ∈ Finset.Ioo (-(m:ℤ)) (m:ℤ), f k).re =
      T/2 + T/2*(2/Real.pi)*(radixDFT (2*m) w (packedOddSeed (2*m)) j).re := by
    rw [sum_symmetric_open_int_band (m:ℤ) (by exact_mod_cast hm) f, Complex.add_re,
      Complex.re_sum, ← positiveFourierIndex_map, Finset.sum_map, hrad, Finset.mul_sum]
    have hf0 : (f 0).re=T/2 := by simp [f,fourierHalfWeight_zero]
    rw [hf0]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hks : k+1 < m := by have H := Finset.mem_range.mp hk; omega
    change (f ((k:ℤ)+1)+f (-((k:ℤ)+1))).re = _
    simpa only [Nat.cast_add,Nat.cast_one] using hpairs (k+1) (by omega) hks
  unfold witnessNodeWeight
  change ((∑ k ∈ Finset.Ioo (-(m:ℤ)) (m:ℤ), f k)/((2*m:ℕ):ℂ)).re = _
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re,hsum]
  have hN : (((2*m:ℕ):ℝ)) ≠ 0 := by
    exact_mod_cast (show 2*m ≠ 0 by omega)
  field_simp [hN] <;> ring

#print axioms witnessNodeWeight_re_eq_exact_packed_fft

end Nuttall
