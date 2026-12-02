import Nuttall.ShiftScalarCentralEnvelope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Nuttall

open scoped BigOperators Real

/-- Exact rational even moments of the cosine over a full angle. -/
def cosineEvenAverage : ℕ → ℚ
  | 0 => 1
  | n+1 => ((2*n+1 : ℕ) : ℚ) / ((2*n+2 : ℕ) : ℚ) * cosineEvenAverage n

theorem integral_cos_even_full (n : ℕ) :
    (∫ θ in (0:ℝ)..2*π, (Real.cos θ)^(2*n)) =
      (2*π) * (cosineEvenAverage n : ℝ) := by
  induction n with
  | zero => simp [cosineEvenAverage]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega, integral_cos_pow, ih]
    simp only [Real.sin_zero, Real.sin_two_pi, mul_zero, sub_self, zero_div, zero_add,
      cosineEvenAverage]
    push_cast
    ring

private theorem abs_exp_sub_sum_le {y : ℝ} {N : ℕ} (h : |y| / (N.succ:ℝ) ≤ 1/2) :
    |Real.exp y - ∑ j ∈ Finset.range N, y^j/(j.factorial:ℝ)| ≤
      |y|^N/(N.factorial:ℝ)*2 := by
  have H := Complex.exp_bound' (x := (y:ℂ)) (n := N) (by simpa using h)
  have heq : ((Real.exp y - ∑ j ∈ Finset.range N, y^j/(j.factorial:ℝ) : ℝ) : ℂ) =
      Complex.exp (y:ℂ) - ∑ j ∈ Finset.range N, (y:ℂ)^j/(j.factorial:ℂ) := by
    push_cast
    simp
  rw [← heq] at H
  simpa only [Complex.norm_real, Real.norm_eq_abs] using H

/-- A rational upper certificate for the Gaussian mean below the large-parameter
cutoff. The final term bounds the absolute Taylor remainder before integration. -/
def gaussianTaylorUpper (a : ℚ) (N : ℕ) : ℚ :=
  (∑ j ∈ Finset.range N, ((-a)^j/(j.factorial:ℚ))*cosineEvenAverage j) +
    a^N/(N.factorial:ℚ)*2

theorem shiftAngularGaussianMean_le_taylorUpper {a : ℚ} (ha : 0 ≤ a)
    (N : ℕ) (hN : (a:ℝ)/(N.succ:ℝ) ≤ 1/2) :
    shiftAngularGaussianMean a ≤ gaussianTaylorUpper a N := by
  let z (θ : ℝ) := -(a:ℝ) * (Real.cos θ)^2
  let P (j : ℕ) (θ : ℝ) := ((-(a:ℝ))^j/(j.factorial:ℝ)) * (Real.cos θ)^(2*j)
  let ε : ℝ := (a:ℝ)^N/(N.factorial:ℝ)*2
  have hP (θ : ℝ) : (∑ j ∈ Finset.range N, z θ^j/(j.factorial:ℝ)) =
      ∑ j ∈ Finset.range N, P j θ := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [z, P]
    rw [mul_pow, ← pow_mul]
    ring
  have hz (θ : ℝ) : |z θ| ≤ (a:ℝ) := by
    have ha' : 0 ≤ (a:ℝ) := by exact_mod_cast ha
    have hc : (Real.cos θ)^2 ≤ 1 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩) 2
      simpa only [sq_abs, one_pow] using hh
    rw [show |z θ| = (a:ℝ) * (Real.cos θ)^2 by
      simp only [z, abs_mul, abs_neg, abs_of_nonneg ha', abs_of_nonneg (sq_nonneg (Real.cos θ))]]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc ha'
  have hf (θ : ℝ) : Real.exp (z θ) ≤ (∑ j ∈ Finset.range N, P j θ) + ε := by
    have he := abs_exp_sub_sum_le (N := N)
      ((div_le_div_of_nonneg_right (hz θ) (by positivity)).trans hN)
    have hrem : |z θ|^N/(N.factorial:ℝ)*2 ≤ ε := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hz θ) _) (by positivity))
        (by norm_num)
    have hh := (abs_le.mp (he.trans hrem)).2
    rw [hP] at hh
    linarith only [hh]
  have hc : Continuous (fun θ => Real.exp (z θ)) := by unfold z; fun_prop
  have hPc (j : ℕ) : Continuous (P j) := by unfold P; fun_prop
  have hsumc : Continuous (fun θ => ∑ j ∈ Finset.range N, P j θ) :=
    continuous_finsetSum _ (fun j _ => hPc j)
  have hI : (∫ θ in (0:ℝ)..2*π, Real.exp (z θ)) ≤
      ∫ θ in (0:ℝ)..2*π, (∑ j ∈ Finset.range N, P j θ) + ε :=
    intervalIntegral.integral_mono_on (by positivity) (hc.intervalIntegrable _ _)
      ((hsumc.add continuous_const).intervalIntegrable _ _) (fun θ _ => hf θ)
  have hfactor (j : ℕ) :
      (∫ θ in (0:ℝ)..2*π, P j θ) =
        (2*π)*((-(a:ℝ))^j/(j.factorial:ℝ)* (cosineEvenAverage j : ℝ)) := by
    unfold P
    rw [intervalIntegral.integral_const_mul, integral_cos_even_full]
    ring
  rw [intervalIntegral.integral_add (hsumc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_finsetSum
      (fun j _ => (hPc j).intervalIntegrable _ _)] at hI
  simp only [hfactor, ← Finset.mul_sum, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hI
  rw [← mul_add] at hI
  unfold shiftAngularGaussianMean gaussianTaylorUpper
  push_cast
  let T : ℝ := (∑ j ∈ Finset.range N,
    ((-(a:ℝ))^j/(j.factorial:ℝ))*(cosineEvenAverage j : ℝ)) + ε
  change (1/(2*π))*(∫ θ in (0:ℝ)..2*π, Real.exp (z θ)) ≤ T
  have hπ : 0 < 2*π := by positivity
  rw [one_div, inv_mul_eq_div]
  exact (div_le_iff₀ hπ).2 (hI.trans_eq (mul_comm _ _))

#print axioms integral_cos_even_full
#print axioms shiftAngularGaussianMean_le_taylorUpper

end Nuttall
