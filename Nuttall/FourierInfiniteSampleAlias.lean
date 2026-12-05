import Nuttall.FourierInfiniteAliasError

namespace Nuttall

open scoped BigOperators

/-- Apply infinite-series alias control to the actual vector of samples.
The proof of equality at the nodes is a separate premise, so no finite
truncation is silently substituted for the periodized integrand. -/
theorem norm_dftSample_error_of_series {N : ℕ} (hN : 0 < N) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {k : ℤ} (hk : 2*|k| < (N:ℤ))
    (c : ℤ → ℂ) (samples : ℕ → ℂ) {q C : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hC : 0 ≤ C) (hc : ∀ m, ‖c m‖ ≤ C*q^m.natAbs)
    (hs : ∀ j ∈ Finset.range N, samples j = ∑' m : ℤ, c m*(ζ^m)^j) :
    ‖(∑ j ∈ Finset.range N, samples j*(ζ^(-k))^j)/(N:ℂ)-c k‖ ≤
      C*(2*q^(N/2)/(1-q)) := by
  have hn : ζ ≠ 0 := hζ.ne_zero hN.ne'
  have he (j : ℕ) (hj : j ∈ Finset.range N) :
      samples j*(ζ^(-k))^j = ∑' m : ℤ, c m*(ζ^(m-k))^j := by
    rw [hs j hj,← tsum_mul_right]
    apply tsum_congr
    intro m
    rw [mul_assoc,← mul_pow,← zpow_add₀ hn,sub_eq_add_neg]
  rw [Finset.sum_congr rfl he]
  exact norm_infinite_alias_error hN hζ hk c hq hq' hC hc

#print axioms norm_dftSample_error_of_series

end Nuttall
