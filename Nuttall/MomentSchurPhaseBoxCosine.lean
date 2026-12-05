import Nuttall.MomentSchurPhasePolarWeights
import Nuttall.MomentSchurPhaseBoxDeterminant
import Nuttall.MomentSchurPhaseBoxPositiveMass

namespace Nuttall

open scoped BigOperators
open Polynomial

private theorem phasePolar_mean {α ι : Type*} [Fintype α] [Fintype ι]
    (z : ι → ℂ) (u : α → ι → ℕ) (Z : ℝ) :
    ((∑ a, ∏ i, z i ^ u a i) / (Z:ℂ)).re =
      ∑ a, (phasePolarWeight z (u a)/Z)*Real.cos (phasePolarAngle z (u a)) := by
  rw [div_eq_mul_inv, Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [phasePolar_monomial]
  have hdiv :
      (phasePolarWeight z (u a) : ℂ) * Complex.exp ((phasePolarAngle z (u a) : ℂ) * Complex.I)
          * (Z : ℂ)⁻¹ =
        ((phasePolarWeight z (u a) / Z : ℝ) : ℂ) *
          Complex.exp ((phasePolarAngle z (u a) : ℂ) * Complex.I) := by
    push_cast
    rw [div_eq_mul_inv, mul_right_comm]
  rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- The finite normalized determinant equals the cosine mean of the
actual matrix phases after one further positive normalization.
In particular that normalizing mass is at least one. -/
theorem schurToeplitz_finite_real_eq_phaseMean {n r b : ℕ}
    (x : Fin (n+1) → ℂ) (y : Fin b → ℂ) (hx : ∀ i, x i≠0) :
    let v : Fin (n+1+b) → ℂ := Fin.addCases x y
    let a : ℤ → ℂ := fun k =>
      if k<0 then 0 else (∏ i, (1+C (v i)*X : ℂ[X])).coeff k.toNat
    let D := (Matrix.of (fun i j : Fin r => a (((n+1:ℕ):ℤ)+(j.val:ℤ)-(i.val:ℤ)))).det
    let z (p : Fin (n+1) × Fin b) := (x p.1)⁻¹ * y p.2
    let U := SchurPhaseConditionedBox (m:=b) (show n+1≤n+1 from le_rfl) r
    let W (u : U) := phasePolarWeight z (fun p => (u.val p).val)
    let θ (u : U) := phasePolarAngle z (fun p => (u.val p).val)
    let Z : ℝ := ∑ u, W u
    (1:ℝ) ≤ Z ∧
      (((((∏ i, x i)^r)⁻¹ * D) / (Z:ℂ))).re =
        ∑ u : U, (W u/Z)*Real.cos (θ u) := by
  dsimp only
  constructor
  · exact schurPhaseConditionedBox_absolute_total_ge_one (show n+1≤n+1 from le_rfl) r
      (fun p => ‖(x p.1)⁻¹ * y p.2‖) (fun _ => norm_nonneg _)
  · rw [schurToeplitz_normalized_eq_phaseBox x y hx]
    exact phasePolar_mean _ _ _

#print axioms schurToeplitz_finite_real_eq_phaseMean

end Nuttall
