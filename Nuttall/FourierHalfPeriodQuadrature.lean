import Nuttall.FourierGeometricAliasTail

namespace Nuttall

open scoped BigOperators

noncomputable def fourierHalfMode (T : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*(k:ℝ)*x/T : ℝ):ℂ)*Complex.I)

noncomputable def fourierHalfWeight (T : ℝ) (k : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..T/2, fourierHalfMode T k x

theorem norm_fourierHalfMode (T : ℝ) (k : ℤ) (x : ℝ) :
    ‖fourierHalfMode T k x‖ = 1 := by
  simp [fourierHalfMode,Complex.norm_exp,Complex.mul_re]

theorem norm_fourierHalfWeight_le {T : ℝ} (hT : 0 ≤ T) (k : ℤ) :
    ‖fourierHalfWeight T k‖ ≤ T/2 := by
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=T/2) (f:=fourierHalfMode T k) (C:=1) fun x _ =>
      (norm_fourierHalfMode T k x).le
  simpa only [fourierHalfWeight,one_mul,sub_zero,abs_of_nonneg (by positivity : 0≤T/2)] using H

/-- Integrated Fourier polynomial, with the half-period endpoint weights. -/
theorem integral_finite_fourier_half (T : ℝ) (F : Finset ℤ) (c : ℤ → ℂ) :
    (∫ x in (0:ℝ)..T/2,∑ k ∈ F,c k*fourierHalfMode T k x) =
      ∑ k ∈ F,fourierHalfWeight T k*c k := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_const_mul, fourierHalfWeight, mul_comm]
  · intro k hk
    exact Continuous.intervalIntegrable (by unfold fourierHalfMode; fun_prop) _ _

noncomputable def sampledFourierCoeff (N : ℕ) (ζ : ℂ) (F : Finset ℤ)
    (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  (∑ j ∈ Finset.range N, ∑ m ∈ F,c m*(ζ^(m-k))^j)/(N:ℂ)

/-- Summing over the retained weights does not hide the logarithmic
weight factor; this is kept explicit for the sharper numerical bound. -/
theorem norm_fourier_half_alias_le {N : ℕ} (hN : 0<N) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {F K : Finset ℤ} (hKF : K ⊆ F)
    (hBand : ∀ k∈K, 2*|k| < (N:ℤ))
    (T : ℝ) (c : ℤ → ℂ) {q C : ℝ} (hq : 0≤q) (hq' : q<1) (hC : 0≤C)
    (hc : ∀ m∈F, ‖c m‖ ≤ C*q^m.natAbs) :
    ‖∑ k∈K, fourierHalfWeight T k*(sampledFourierCoeff N ζ F c k-c k)‖ ≤
      (∑ k∈K, ‖fourierHalfWeight T k‖)* (C*(2*q^(N/2)/(1-q))) := by
  refine (norm_weighted_finite_alias_error hN hζ hKF c (fourierHalfWeight T)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left (finite_geometric_alias_tail (hBand k hk) c hq hq' hC hc)
    (norm_nonneg _)

/-- Norm of the integrated Fourier terms omitted from the retained band. -/
theorem norm_fourier_half_omitted_le {T : ℝ} (hT : 0≤T) (F : Finset ℤ) (c : ℤ → ℂ)
    {q C : ℝ} (hq : 0≤q) (hq' : q<1) (hC : 0≤C)
    (L : ℕ) (hL : ∀ m∈F, L≤m.natAbs)
    (hc : ∀ m∈F, ‖c m‖ ≤ C*q^m.natAbs) :
    ‖∑ k∈F, fourierHalfWeight T k*c k‖ ≤ (T/2*C)*(2*q^L/(1-q)) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k∈F, (T/2*C)*q^k.natAbs := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul,mul_assoc]
      exact mul_le_mul (norm_fourierHalfWeight_le hT k) (hc k hk) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (finite_geometric_tail_int F hq hq' L hL) (by positivity)

#print axioms integral_finite_fourier_half
#print axioms norm_fourier_half_alias_le
#print axioms norm_fourier_half_omitted_le

end Nuttall
