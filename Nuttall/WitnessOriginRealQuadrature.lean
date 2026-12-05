import Nuttall.FourierExactPackedNodeWeight

namespace Nuttall

open scoped BigOperators

/-- Each periodic real-axis value contributes through the real part
of the exact packed FFT node weight, with the constant mode present. -/
theorem witnessOrigin_real_quadrature
    {T : ℝ} (hT : 0 < T) (m : ℕ) (hm : 0<m) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.Ioo (-(m:ℤ)) (m:ℤ), fourierHalfWeight T k *
      ((∑ j ∈ Finset.range (2*m), (F j:ℂ)*((witnessDFTRoot (2*m))^(-k))^j)/
        ((2*m:ℕ):ℂ))).re =
      ∑ j ∈ Finset.range (2*m), T/(2*((2*m:ℕ):ℝ)) *
        (1+(radixDFT (2*m) (witnessDFTRoot (2*m)) (packedOddSeed (2*m)) j).re*
          (2/Real.pi))*F j := by
  rw [sum_halfWeights_dft_eq_node_quadrature]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    witnessNodeWeight_re_eq_exact_packed_fft hT m hm]
  ring

#print axioms witnessOrigin_real_quadrature

end Nuttall
