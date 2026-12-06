import Nuttall.FourierInfiniteHalfQuadrature
import Nuttall.FourierInfiniteSampleAlias

namespace Nuttall

open scoped BigOperators

/-- The normalized DFT of a finite sample vector. The samples can
come from an infinite, rather than a truncated, Fourier series. -/
noncomputable def witnessDFTSamples (N : ℕ) (ζ : ℂ) (samples : ℕ → ℂ) (k : ℤ) : ℂ :=
  (∑ j ∈ Finset.range N, samples j*(ζ^(-k))^j)/(N:ℂ)

/-- Simultaneous error bound for omission and aliasing when the samples
are exact values of an absolutely convergent Fourier series. Rounded
coefficients can be included as an independent error allowance δ. -/
theorem norm_witness_half_infinite_dft_error
    {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {T : ℝ} (hT : 0 ≤ T) (K : Finset ℤ)
    (hBand : ∀ k ∈ K, 2*|k| < (N:ℤ))
    (hL : ∀ k ∉ K, N/2 ≤ k.natAbs)
    (c : ℤ → ℂ) (samples : ℕ → ℂ) (a : ℤ → ℂ)
    {q C δ : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hC : 0 ≤ C)
    (hc : ∀ k, ‖c k‖ ≤ C*q^k.natAbs)
    (hs : ∀ j ∈ Finset.range N, samples j = ∑' n : ℤ, c n*(ζ^n)^j)
    (ha : ∀ k ∈ K, ‖witnessDFTSamples N ζ samples k-a k‖ ≤ δ) :
    ‖(∫ x in (0:ℝ)..T/2, ∑' k : ℤ, c k*fourierHalfMode T k x) -
      ∑ k ∈ K, fourierHalfWeight T k*a k‖ ≤
      (T/2*C)*(2*q^(N/2)/(1-q))+
      (∑ k ∈ K, ‖fourierHalfWeight T k‖)*(C*(2*q^(N/2)/(1-q))+δ) := by
  have hgeo : Summable (fun k : ℤ => q^k.natAbs) :=
    summable_of_sum_le (fun k => pow_nonneg hq k.natAbs)
      (fun F => finite_geometric_tail_int F hq hq' 0 (fun _ _ => Nat.zero_le _))
  have hsum : Summable (fun k : ℤ => ‖c k‖) :=
    (hgeo.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hc
  rw [integral_infinite_fourier_half hT c hsum]
  have hO := norm_fourier_half_infinite_omitted_le hT K c hq hq' hC hc (N/2) hL
  let w := fourierHalfWeight T
  let M := C*(2*q^(N/2)/(1-q))+δ
  have hE (k : ℤ) (hk : k ∈ K) : ‖c k-a k‖ ≤ M := by
    have H := norm_dftSample_error_of_series hN hζ (hBand k hk) c samples hq hq' hC hc hs
    change ‖witnessDFTSamples N ζ samples k - c k‖ ≤ _ at H
    exact (norm_sub_le_norm_sub_add_norm_sub _ (witnessDFTSamples N ζ samples k) _).trans
      (add_le_add (by rwa [norm_sub_rev]) (ha k hk))
  have hv : ‖(∑ k ∈ K, w k*c k) - ∑ k ∈ K, w k*a k‖ ≤
      (∑ k ∈ K, ‖w k‖)*M := by
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro k hk
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (hE k hk) (norm_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ k ∈ K, w k*c k) _).trans
    (add_le_add hO hv)

#print axioms norm_witness_half_infinite_dft_error

end Nuttall
