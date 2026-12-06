import Nuttall.WitnessFourierErrorConstants

namespace Nuttall

/-- Combining the omitted modes and aliases with the half-period weight
budget leaves ample room under the preprint's 10^9 factor. The separate
fixed-point error is not presumed and remains an explicit term. -/
theorem witness_fourier_quadrature_budget
    {T C B E δ : ℝ} (hT : 0 < T) (hT' : T ≤ 12) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hB' : B ≤ 600*T) (hE : 0 ≤ E) (hCE : T*C ≤ 6840*E)
    (hδ : 0 ≤ δ) {N : ℕ} (hN : 2 ∣ N) :
    let q := witnessQuarterRatio T
    let a := 2*q^(N/2)/(1-q)
    (T/2*C)*a+B*(C*a+δ) ≤
      (10:ℝ)^9*E*Real.exp (-Real.pi*(N:ℝ)/(4*T))+(600*T)*δ := by
  let q := witnessQuarterRatio T
  let Q := q^(N/2)
  let a := 2*Q/(1-q)
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hQ : 0 ≤ Q := pow_nonneg hq _
  have hden : 0 < 1-q := by
    have H := witnessQuarterRatio_le hT hT'
    change q ≤ 8/9 at H
    linarith only [H]
  have hA : 0 ≤ a := div_nonneg (mul_nonneg (by norm_num) hQ) hden.le
  have hA' : a ≤ 18*Q := by
    have H := mul_le_mul_of_nonneg_right (two_div_one_sub_witnessQuarterRatio_le hT hT') hQ
    change 2/(1-q)*Q ≤ _ at H
    change _ ≤ _
    dsimp [a]
    convert H using 1 <;> ring
  have hW : T/2+B ≤ 601*T := by linarith only [hB',hT]
  have hWE : (T/2+B)*C ≤ 601*(6840*E) := by
    calc
      _ ≤ (601*T)*C := mul_le_mul_of_nonneg_right hW hC
      _ = 601*(T*C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCE (by norm_num)
  change (T/2*C)*a+B*(C*a+δ) ≤ _
  rw [← witnessQuarterRatio_pow_half N hN]
  change _ ≤ (10:ℝ)^9*E*Q+(600*T)*δ
  calc
    _ = ((T/2+B)*C)*a+B*δ := by ring
    _ ≤ (601*(6840*E))*a+(600*T)*δ :=
      add_le_add (mul_le_mul_of_nonneg_right hWE hA) (mul_le_mul_of_nonneg_right hB' hδ)
    _ ≤ (601*(6840*E))*(18*Q)+(600*T)*δ :=
      add_le_add (mul_le_mul_of_nonneg_left hA' (by positivity)) le_rfl
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      calc
        _ = (601*6840*18:ℝ)*(E*Q) := by ring
        _ ≤ (10:ℝ)^9*(E*Q) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hE hQ)
        _ = _ := by ring

#print axioms witness_fourier_quadrature_budget

end Nuttall
