import Nuttall.FourierRoundedOddSeed
import Nuttall.FourierExactGridPhase
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open private packedOddIndex packedOddSign packedOddActive from Nuttall.FourierRoundedOddSeed

/-- The nonzero odd coefficients are placed at k and N−k, with
opposite imaginary signs. No Nyquist or zero term is used. -/
theorem packedOddSeed_pair {m k : ℕ} (hk : 0 < k) (hm : k<m) (ho : k%2=1) :
    packedOddSeed (2*m) k = ⟨0,-1/(k:ℝ)⟩ ∧
    packedOddSeed (2*m) (2*m-k) = ⟨0,1/(k:ℝ)⟩ := by
  have H : (2*m)/2=m := by omega
  have H₁ : k ≤ 2*m-k := by omega
  have H₂ : 2*m-(2*m-k)=k := by omega
  have H₃ : ¬2*m-k < m := by omega
  constructor
  · simp [packedOddSeed,packedOddActive,packedOddIndex,packedOddSign,
      H,Nat.min_eq_left H₁,hk,hm,ho]
  · simp [packedOddSeed,packedOddActive,packedOddIndex,packedOddSign,
      H,H₂,Nat.min_eq_right H₁,hk,hm,ho,H₃]

/-- At each node the paired real contribution is exactly +2 sin / k.
This fixes the sign convention connecting the positive-phase FFT
with half-period integrated weights. -/
theorem packedOddSeed_pair_re {m k : ℕ} (hk : 0 < k) (hm : k<m) (ho : k%2=1)
    (j : ℕ) :
    (packedOddSeed (2*m) k*((witnessDFTRoot (2*m))^j)^k+
      packedOddSeed (2*m) (2*m-k)*((witnessDFTRoot (2*m))^j)^(2*m-k)).re =
      (2/(k:ℝ))*Real.sin (2*Real.pi*(j:ℝ)*(k:ℝ)/(2*(m:ℝ))) := by
  let N := 2*m
  let w := witnessDFTRoot N
  let a := 2*Real.pi*(j:ℝ)*(k:ℝ)/(2*(m:ℝ))
  have hN : N ≠ 0 := by dsimp [N]; omega
  have hkN : k ≤ N := by dsimp [N]; omega
  have hm₀ : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he : (w^j)^k = Complex.exp ((a:ℂ)*Complex.I) := by
    rw [← pow_mul]
    unfold w witnessDFTRoot
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [a,N]
    push_cast
    field_simp [hm₀] <;> ring
  have hmul : (w^j)^(N-k)*(w^j)^k = 1 := by
    rw [← pow_add,Nat.sub_add_cancel hkN,← pow_mul,Nat.mul_comm,pow_mul,
      (witnessDFTRoot_primitive N hN).pow_eq_one,one_pow]
  have hi : (w^j)^(N-k) = Complex.exp ((-(a:ℂ))*Complex.I) := by
    rw [he] at hmul
    rw [neg_mul,Complex.exp_neg,← one_div]
    exact (eq_div_iff (Complex.exp_ne_zero _)).mpr hmul
  obtain ⟨hp,hn⟩ := packedOddSeed_pair hk hm ho
  change (packedOddSeed N k*(w^j)^k+packedOddSeed N (N-k)*(w^j)^(N-k)).re = _
  rw [hp,hn,he,hi,Complex.exp_mul_I,Complex.exp_mul_I,← Complex.ofReal_neg,
    ← Complex.ofReal_sin,← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_cos]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,zero_add,sub_zero,add_zero,Real.sin_neg]
  change _ = (2/(k:ℝ))*Real.sin a
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]
  ring

#print axioms packedOddSeed_pair_re

end Nuttall
