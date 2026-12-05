import Nuttall.FourierExactNodeWeights
import Nuttall.FourierRoundedOddSeedPairs

namespace Nuttall

/-- At a mesh point the exact half-period pair contribution is
`T/2` times the `2/π`-normalized real packed FFT contribution.
The constant zero mode and the sum over all pairs are separate. -/
theorem fourierHalfWeight_pair_eq_packed_seed {T : ℝ} (hT : 0 < T)
    {m k : ℕ} (hk : 0 < k) (hm : k<m) (ho : k%2=1) (j : ℕ) :
    (fourierHalfWeight T (k:ℤ)*((witnessDFTRoot (2*m))^(-(k:ℤ)))^j +
        fourierHalfWeight T (-(k:ℤ))*((witnessDFTRoot (2*m))^(k:ℤ))^j).re =
      T/2*(2/Real.pi)*
        (packedOddSeed (2*m) k*((witnessDFTRoot (2*m))^j)^k +
          packedOddSeed (2*m) (2*m-k)*((witnessDFTRoot (2*m))^j)^(2*m-k)).re := by
  let x := T*(j:ℝ)/((2*m:ℕ):ℝ)
  have hN : 2*m ≠ 0 := by omega
  have hkz : (k:ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hoz : Odd (k:ℤ) := by
    exact_mod_cast (Nat.odd_iff.mpr ho : Odd k)
  have hp := witnessFourierPhase_at_exact_grid hT.ne' hN (-(k:ℤ)) j
  have hn := witnessFourierPhase_at_exact_grid hT.ne' hN (k:ℤ) j
  have hx : -(2*Real.pi*((-(k:ℤ)):ℝ)/T) = 2*Real.pi*(k:ℝ)/T := by push_cast; ring
  have hy : -(2*Real.pi*((k:ℤ):ℝ)/T) = 2*Real.pi*((-(k:ℤ)):ℝ)/T := by push_cast; ring
  rw [← hp, ← hn]
  simp only [Int.cast_neg] at hx hy ⊢
  rw [hx, hy]
  have H := real_fourierHalfWeight_pair hT hkz hoz x
  simp only [Int.cast_neg,Int.cast_natCast] at H ⊢
  rw [H,Complex.ofReal_re,packedOddSeed_pair_re hk hm ho]
  push_cast
  change 2*(T/(Real.pi*(k:ℝ)))*Real.sin (2*Real.pi*(k:ℝ)*x/T) =
    T/2*(2/Real.pi)*((2/(k:ℝ))*Real.sin (2*Real.pi*(j:ℝ)*(k:ℝ)/(2*(m:ℝ))))
  have harg : 2*Real.pi*(k:ℝ)*x/T = 2*Real.pi*(j:ℝ)*(k:ℝ)/(2*(m:ℝ)) := by
    dsimp [x]
    push_cast
    have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    field_simp [hT.ne', hmR] <;> ring
  rw [harg]
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [hkR, Real.pi_ne_zero] <;> ring

#print axioms fourierHalfWeight_pair_eq_packed_seed

end Nuttall
