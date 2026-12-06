import Nuttall.LimitTwoFirstModeFiniteDifferences
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! Connect the finite gamma weights to the positive part of the integral
in §5.3, independently of the Wronskian representation. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set
open scoped BigOperators

private theorem translate_Ioi_zero (f : ℝ → ℝ) (u : ℝ) :
    (∫ y in Ioi (0:ℝ), f (y+u)) = ∫ y in Ioi u, f y := by
  let e := MeasurableEquiv.addRight u
  have he : MeasurePreserving e volume volume := ⟨e.measurable, map_add_right_eq_self volume u⟩
  have hp : e ⁻¹' Ioi u = Ioi 0 := by
    ext y
    change u < y+u ↔ 0 < y
    simp
  exact ((hp ▸ he.restrict_preimage (s := Ioi u) measurableSet_Ioi).integral_comp' f)

private theorem monomial_gamma_integrable (n : ℕ) :
    IntegrableOn (fun y : ℝ => y^n * Real.exp (-y)) (Ioi 0) := by
  have H := Real.GammaIntegral_convergent (s := (n:ℝ)+1) (by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm] using H

private theorem monomial_gamma_exact (n : ℕ) :
    (∫ y in Ioi (0:ℝ), y^n*Real.exp (-y)) = (n.factorial:ℝ) := by
  have H := Real.Gamma_eq_integral (s := (n:ℝ)+1) (by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, mul_comm] using H.symm

noncomputable def firstModePositiveIntegral (n k : ℕ) (u : ℝ) : ℝ :=
  (∫ y in Ioi u, (y-u)^k * y^n * Real.exp (-y)) / ((n+k).factorial : ℝ)

theorem firstModePositiveIntegral_eq_weight (n k : ℕ) (u : ℝ) :
    firstModePositiveIntegral n k u = Real.exp (-u)*firstModeWeightTotal n k u := by
  unfold firstModePositiveIntegral
  rw [← translate_Ioi_zero (fun y => (y-u)^k*y^n*Real.exp (-y)) u]
  simp only [add_sub_cancel_right]
  let a (j : ℕ) : ℝ := (n.choose j : ℝ)*u^j
  have E (y : ℝ) :
      y^k*(y+u)^n*Real.exp (-(y+u)) =
        Real.exp (-u) * ∑ j : Fin (n+1), a j * (y^(n+k-j.val)*Real.exp (-y)) := by
    rw [add_comm y u, add_pow, Finset.mul_sum, Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j : ℕ => a j * (y^(n+k-j)*Real.exp (-y))), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [show -(u+y) = -u + -y by ring, Real.exp_add, show n+k-j = k+(n-j) by omega, pow_add]
    dsimp [a]
    ring
  simp_rw [E]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => (monomial_gamma_integrable (n+k-j.val)).const_mul _),
    mul_div_assoc]
  simp_rw [integral_const_mul, monomial_gamma_exact]
  congr 1
  unfold firstModeWeightTotal firstModeWeight
  simp only [div_eq_mul_inv, ← Finset.sum_mul, a]

theorem firstModePositiveIntegral_pos (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 < firstModePositiveIntegral n k u := by
  rw [firstModePositiveIntegral_eq_weight]
  exact mul_pos (Real.exp_pos _) (firstModeWeightTotal_pos n k hu)

/-- Formula (5.4) in discrete form for the actual positive gamma
integral, with no derivative in the parameter k. -/
theorem firstModePositiveIntegral_log_differences (n k : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (huN : u ≤ (n+1 : ℝ)/2) :
    let F (i : ℕ) := Real.log (firstModePositiveIntegral n i u)
    |F (k+1)-F k| ≤ 2*u/(n+1 : ℝ) ∧
      0 ≤ (F (k+2)-F (k+1))-(F (k+1)-F k) ∧
      (F (k+2)-F (k+1))-(F (k+1)-F k) ≤ 6*u/(n+1 : ℝ)^2 := by
  simpa only [firstModePositiveIntegral_eq_weight, firstModePositiveLog]
    using firstModePositiveLog_finite_differences n k hu huN

#print axioms firstModePositiveIntegral_eq_weight
#print axioms firstModePositiveIntegral_log_differences
end Nuttall.LimitTwo
