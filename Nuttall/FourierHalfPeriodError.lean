import Nuttall.FourierHalfPeriodQuadrature
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Nuttall

open scoped BigOperators

/-- The nonzero half-period weight is exactly zero for even modes;
only odd modes contribute to the weighted Fourier quadrature. -/
theorem fourierHalfWeight_eq_of_ne_zero {T : ℝ} (hT : 0 < T) {k : ℤ} (hk : k ≠ 0) :
    fourierHalfWeight T k =
      (((-1:ℂ)^k)-1)/(((2:ℂ)*Real.pi*Complex.I*(k:ℂ))/(T:ℂ)) := by
  have he : Complex.exp ((Real.pi:ℂ)*Complex.I*(k:ℂ)) = (-1:ℂ)^k := by
    rw [mul_comm _ (k:ℂ),Complex.exp_int_mul,Complex.exp_pi_mul_I]
  rw [← he, ← integral_fourierMode_half hT hk, fourierHalfWeight]
  apply intervalIntegral.integral_congr
  intro x _
  unfold fourierHalfMode
  congr 1
  push_cast
  ring

theorem fourierHalfWeight_eq_zero_of_even {T : ℝ} (hT : 0 < T) {k : ℤ}
    (hk : k ≠ 0) (he : Even k) : fourierHalfWeight T k = 0 := by
  rw [fourierHalfWeight_eq_of_ne_zero hT hk,he.neg_one_zpow,sub_self,zero_div]

theorem fourierHalfWeight_zero (T : ℝ) : fourierHalfWeight T 0 = ((T/2:ℝ):ℂ) := by
  simp [fourierHalfWeight,fourierHalfMode]

/-- Recover a finite weighted Fourier integral from approximate DFT
coefficients. The separate error terms are omitted frequencies, sampling
aliases, and arithmetic error, with the actual half-period weight sum. -/
theorem fourierHalfPeriod_finite_error {N : ℕ} (hN : 0<N) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {T : ℝ} (hT : 0≤T) {F K : Finset ℤ}
    (hKF : K⊆F) (hBand : ∀ k∈K,2*|k| < (N:ℤ))
    (c a : ℤ → ℂ) {q C δ : ℝ} (hq : 0≤q) (hq' : q<1) (hC : 0≤C)
    (hc : ∀ m∈F, ‖c m‖≤C*q^m.natAbs) (L : ℕ) (hL : ∀ m∈F\K,L≤m.natAbs)
    (hApprox : ∀ k∈K, ‖sampledFourierCoeff N ζ F c k-a k‖≤δ) :
    ‖(∫ x in (0:ℝ)..T/2,∑ k∈F,c k*fourierHalfMode T k x) -
      ∑ k∈K,fourierHalfWeight T k*a k‖ ≤
      (T/2*C)*(2*q^L/(1-q))+
      (∑ k∈K,‖fourierHalfWeight T k‖)*(C*(2*q^(N/2)/(1-q))+δ) := by
  classical
  let w := fourierHalfWeight T
  let b := sampledFourierCoeff N ζ F c
  have hsplit : (∑ k∈F,w k*c k) = (∑ k∈F\K,w k*c k)+(∑ k∈K,w k*c k) :=
    (Finset.sum_sdiff hKF).symm
  have hA := norm_fourier_half_alias_le hN hζ hKF hBand T c hq hq' hC hc
  change ‖∑ k∈K,w k*(b k-c k)‖ ≤ _ at hA
  have hO := norm_fourier_half_omitted_le hT (F\K) c hq hq' hC L hL
    (fun m hm => hc m (Finset.mem_sdiff.mp hm).1)
  have hE : ‖∑ k∈K,w k*(b k-a k)‖ ≤ (∑ k∈K,‖w k‖)*δ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hApprox k hk) (norm_nonneg _)
  rw [integral_finite_fourier_half]
  change ‖(∑ k∈F,w k*c k)-(∑ k∈K,w k*a k)‖ ≤ _
  rw [hsplit]
  have he : ((∑ k∈F\K,w k*c k)+(∑ k∈K,w k*c k))-(∑ k∈K,w k*a k) =
      (∑ k∈F\K,w k*c k) - (∑ k∈K,w k*(b k-c k)) + (∑ k∈K,w k*(b k-a k)) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  rw [he, mul_add, ← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hO hA)) hE)

#print axioms fourierHalfWeight_eq_of_ne_zero
#print axioms fourierHalfPeriod_finite_error

end Nuttall
