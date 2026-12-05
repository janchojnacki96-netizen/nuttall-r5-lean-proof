import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

noncomputable def schurGeometricMass (q : ℝ) (k : ℕ) : ℝ :=
  (1-q)*q^k

theorem schurGeometricMass_hasSum {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) :
    HasSum (schurGeometricMass q) 1 := by
  have H := (hasSum_geometric_of_lt_one h₀ h₁).mul_left (1-q)
  have he : (1-q)*(1-q)⁻¹ = 1 := mul_inv_cancel₀ (sub_pos.mpr h₁).ne'
  rwa [he] at H

theorem schurGeometricMass_mean_hasSum {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) :
    HasSum (fun k : ℕ => schurGeometricMass q k * (k:ℝ)) (q/(1-q)) := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg h₀]
  have H := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1-q)
  have hd : 1-q ≠ 0 := (sub_pos.mpr h₁).ne'
  have he : (1-q)*(q/(1-q)^2) = q/(1-q) := by
    field_simp [hd]
  rw [he] at H
  simpa only [schurGeometricMass,mul_assoc,mul_left_comm,mul_comm] using H

theorem schurGeometricMass_second_hasSum {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) :
    HasSum (fun k : ℕ => schurGeometricMass q k * (k:ℝ)^2) (q*(1+q)/(1-q)^2) := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg h₀]
  have H := (hasSum_sq_mul_geometric_of_norm_lt_one hn).mul_left (1-q)
  have hd : 1-q ≠ 0 := (sub_pos.mpr h₁).ne'
  have he : (1-q)*(q*(1+q)/(1-q)^3) = q*(1+q)/(1-q)^2 := by
    field_simp [hd]
  rw [he] at H
  simpa only [schurGeometricMass,mul_assoc,mul_left_comm,mul_comm] using H

theorem schurGeometricMass_variance {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) :
    (∑' k : ℕ, schurGeometricMass q k * (k:ℝ)^2) -
      (∑' k : ℕ, schurGeometricMass q k * (k:ℝ))^2 = q/(1-q)^2 := by
  rw [(schurGeometricMass_second_hasSum h₀ h₁).tsum_eq,
    (schurGeometricMass_mean_hasSum h₀ h₁).tsum_eq]
  have hd : 1-q ≠ 0 := (sub_pos.mpr h₁).ne'
  field_simp [hd]
  ring

/-- Scalar inequalities used after summing the independent means
and variances of the two columns at one ordinate. -/
theorem schurGeometricMoments_le_of_ratio {q α A : ℝ}
    (hq₀ : 0 ≤ q) (hqa : q ≤ α) (ha : α < 1) (hqA : q ≤ A) :
    q/(1-q) ≤ A/(1-α) ∧ q/(1-q)^2 ≤ A/(1-α)^2 := by
  have hd : 0 < 1-α := sub_pos.mpr ha
  have hd' : 1-α ≤ 1-q := sub_le_sub_left hqa 1
  constructor
  · exact div_le_div₀ (hq₀.trans hqA) hqA hd hd'
  · exact div_le_div₀ (hq₀.trans hqA) hqA (pow_pos hd 2) (pow_le_pow_left₀ hd.le hd' 2)

#print axioms schurGeometricMass_mean_hasSum
#print axioms schurGeometricMass_variance
#print axioms schurGeometricMoments_le_of_ratio

end Nuttall
