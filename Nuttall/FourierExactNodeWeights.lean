import Nuttall.FourierHalfPeriodError
import Nuttall.FourierExactGridPhase

import Mathlib.Tactic.LinearCombination
namespace Nuttall

open scoped BigOperators

noncomputable def witnessNodeWeight (T : ℝ) (N : ℕ) (ζ : ℂ)
    (K : Finset ℤ) (j : ℕ) : ℂ :=
  (∑ k ∈ K, fourierHalfWeight T k * (ζ^(-k))^j)/(N:ℂ)

/-- Summing the integrated interpolant coefficients is exactly the same
linear quadrature as weighting the sample values at the original grid. -/
theorem sum_halfWeights_dft_eq_node_quadrature
    (T : ℝ) (N : ℕ) (ζ : ℂ) (K : Finset ℤ) (f : ℕ → ℂ) :
    (∑ k ∈ K, fourierHalfWeight T k *
      ((∑ j ∈ Finset.range N, f j*(ζ^(-k))^j)/(N:ℂ))) =
      ∑ j ∈ Finset.range N, f j * witnessNodeWeight T N ζ K j := by
  unfold witnessNodeWeight
  simp only [← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem fourierHalfWeight_eq_odd {T : ℝ} (hT : 0 < T)
    {k : ℤ} (hk : k ≠ 0) (ho : Odd k) :
    fourierHalfWeight T k = ((T/(Real.pi*(k:ℝ)):ℝ):ℂ)*Complex.I := by
  rw [fourierHalfWeight_eq_of_ne_zero hT hk,ho.neg_one_zpow]
  have hTc : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hpc : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hTc,hkc,hpc,Complex.I_ne_zero]
  ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- A positive odd frequency and its negative contribute the sine node
weight, with the exact sign and factor of two. -/
theorem real_fourierHalfWeight_pair {T : ℝ} (hT : 0 < T)
    {k : ℤ} (hk : k ≠ 0) (ho : Odd k) (x : ℝ) :
    fourierHalfWeight T k * fourierWitnessPhase (2*Real.pi*(k:ℝ)/T) (x:ℂ) +
      fourierHalfWeight T (-k) * fourierWitnessPhase (2*Real.pi*((-k:ℤ):ℝ)/T) (x:ℂ) =
        ((2*(T/(Real.pi*(k:ℝ)))*Real.sin (2*Real.pi*(k:ℝ)*x/T):ℝ):ℂ) := by
  rw [fourierHalfWeight_eq_odd hT hk ho, fourierHalfWeight_eq_odd hT (neg_ne_zero.mpr hk) (by simpa using ho)]
  have he (ω : ℝ) :
      fourierWitnessPhase ω (x:ℂ) = Complex.exp (((-ω*x:ℝ):ℂ)*Complex.I) := by
    unfold fourierWitnessPhase
    congr 1
    push_cast
    ring
  rw [he,he]
  simp only [Int.cast_neg]
  have hx : -(2*Real.pi*(k:ℝ)/T)*x = -(2*Real.pi*(k:ℝ)*x/T) := by ring
  have hy : -(2*Real.pi*(-(k:ℝ))/T)*x = 2*Real.pi*(k:ℝ)*x/T := by ring
  have hden : T/(Real.pi*(-(k:ℝ))) = -(T/(Real.pi*(k:ℝ))) := by rw [mul_neg, div_neg]
  rw [hx,hy,hden,Complex.exp_mul_I,Complex.exp_mul_I]
  -- Use the real and imaginary projections to avoid an extra hypothesis
  -- about the Fourier interval and to keep the sign convention visible.
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Real.cos_neg,Real.sin_neg] <;> ring

#print axioms sum_halfWeights_dft_eq_node_quadrature
#print axioms fourierHalfWeight_eq_odd
#print axioms real_fourierHalfWeight_pair

end Nuttall
