import Nuttall.ShiftParityLayerCore
import Nuttall.ShiftCentralEntry
import Nuttall.ShiftOffCentral

namespace Nuttall

open scoped BigOperators Real Matrix.Norms.L2Operator

/-- Gaussian parameter for one parity layer. `h` is the residual exponent. -/
noncomputable def parityLayerGaussianParameter (M h p a : ℕ) (d : ℝ) : ℝ :=
  let t : ℝ := (h:ℝ)/2+p+2*a
  max 0 ((M:ℝ)-2*t-2*t^2) * (shiftCosine d*d)^2

private theorem shiftAngularGaussianMean_zero : shiftAngularGaussianMean 0 = 1 := by
  unfold shiftAngularGaussianMean
  have H : 2*π ≠ 0 := by positivity
  simp only [neg_zero, zero_mul, Real.exp_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  field_simp [H]

/-- The angular mean of the clipped Gaussian bounds every reflection-power
entry in a parity layer; the noncentral case uses the orthogonal bound. -/
theorem abs_shiftReflectionPower_entry_parityGaussian {M k p a : ℕ} {d : ℝ}
    (hd : 0 < d) (hd₁ : d < 1) (hk : 2*(k-1) ≤ M) (i j : Fin k)
    (hi : (M:ℝ)/2-i.val ≤ ((M-2*(k-1):ℕ):ℝ)/2+p+2*a)
    (hj : (M:ℝ)/2-j.val ≤ ((M-2*(k-1):ℕ):ℝ)/2+p+2*a) :
    |shiftReflectionPower M k d i j| ≤
      shiftAngularGaussianMean (parityLayerGaussianParameter M (M-2*(k-1)) p a d) := by
  let t : ℝ := ((M-2*(k-1):ℕ):ℝ)/2+p+2*a
  change _ ≤ shiftAngularGaussianMean (max 0 ((M:ℝ)-2*t-2*t^2)*(shiftCosine d*d)^2)
  by_cases hb : 0 ≤ (M:ℝ)-2*t-2*t^2
  · rw [max_eq_right hb]
    exact abs_shiftReflectionPower_entry_gaussianMean hd hd₁ hk i j hi hj
  · rw [max_eq_left (le_of_not_ge hb), zero_mul, shiftAngularGaussianMean_zero]
    exact abs_reflectionPower_entry_le_one (by omega) hd.le hd₁.le i j

/-- A validated array of bounds for the first `m` Gaussian means yields a
norm bound for one parity block. Outside the table use the contraction. -/
theorem norm_shiftLayerParity_le_gaussianTable {M k p m : ℕ} {d : ℝ}
    (hd : 0 < d) (hd₁ : d < 1) (hk : 2*(k-1) ≤ M)
    (F : ℕ → ℝ) (hF : ∀ a, 0 ≤ F a)
    (hcheck : ∀ a < m, shiftAngularGaussianMean
      (parityLayerGaussianParameter M (M-2*(k-1)) p a d) ≤ F a) :
    let s := shiftScale d
    let x := s^4
    ‖shiftLayerParity M k p d‖ ≤ s^(M-2*(k-1)+2*p) *
      Real.sqrt ((∑ a ∈ Finset.range m,
        x^a * (2 * (∑ j ∈ Finset.range a, x^j) + x^a) * (F a)^2) +
        2*x^m/(1-x)^2) := by
  let G (a : ℕ) := if a < m then F a else 1
  have hG (a : ℕ) : 0 ≤ G a := by
    by_cases h : a < m <;> simp [G, h, hF]
  have htail (a : ℕ) (ha : m ≤ a) : G a ≤ 1 := by simp [G, not_lt.mpr ha]
  have hnorm := norm_shiftLayerParity_le hd hd₁ hk G hG htail
    (fun i j a hi hj => by
      by_cases ha : a < m
      · exact (abs_shiftReflectionPower_entry_parityGaussian hd hd₁ hk i j hi hj).trans
          (by simpa only [G, ite_eq_left ha] using hcheck a ha)
      · simpa only [G, ite_eq_right ha] using
          abs_reflectionPower_entry_le_one (M := M) (by omega) hd.le hd₁.le i j)
  let x := shiftScale d^4
  have H : (∑ a ∈ Finset.range m,
      x^a * (2 * (∑ j ∈ Finset.range a, x^j) + x^a) * (G a)^2) =
      ∑ a ∈ Finset.range m,
        x^a * (2 * (∑ j ∈ Finset.range a, x^j) + x^a) * (F a)^2 := by
    apply Finset.sum_congr rfl
    intro a ha
    dsimp [G]
    rw [ite_eq_left (Finset.mem_range.mp ha)]
  dsimp only [x] at H
  simpa only [H] using hnorm

#print axioms abs_shiftReflectionPower_entry_parityGaussian
#print axioms norm_shiftLayerParity_le_gaussianTable

end Nuttall
