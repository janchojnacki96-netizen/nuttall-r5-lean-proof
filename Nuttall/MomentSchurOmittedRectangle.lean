import Nuttall.MomentSchurTableauBasics
import Nuttall.MomentCauchyTail

namespace Nuttall

open scoped BigOperators

/-- A shape omitted by the rectangle has at least one row of length
at least r+1. Its total degree is therefore at least r+1. -/
theorem schur_degree_ge_of_omitted_rectangle {n r : ℕ} (shape : Fin n → ℕ)
    (h : ¬ ∀ i, shape i≤r) : r+1 ≤ ∑ i, shape i := by
  classical
  push_neg at h
  obtain ⟨i,hi⟩ := h
  exact (Nat.succ_le_iff.mpr hi).trans
    (Finset.single_le_sum (f:=shape) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- The nonnegative Schur terms at the enlarged moduli dominate the
omitted complex terms with a factor v^(-r-1). This lemma is finite
and does not presume the Cauchy identity or equate any sum with the
actual determinant. -/
theorem schur_finite_omitted_rectangle_bound {n a b r : ℕ}
    (S : Finset (Fin n → ℕ)) (X : Fin a → ℂ) (Y : Fin b → ℂ)
    {v : ℝ} (hv : 1≤v) :
    ‖∑ ν ∈ S.filter (fun ν => ¬ ∀ i, ν i≤r),
      schurTableauPolynomial ν X * schurTableauPolynomial ν Y‖ ≤
      (v^(r+1))⁻¹ *
        (∑ ν ∈ S, schurTableauPolynomial ν (fun i => ‖X i‖) *
          schurTableauPolynomial ν (fun j => v*‖Y j‖)) := by
  classical
  let T := S.filter (fun ν => ¬ ∀ i, ν i≤r)
  let d (ν : Fin n → ℕ) := ∑ i, ν i
  let Z (ν : Fin n → ℕ) := schurTableauPolynomial ν X*schurTableauPolynomial ν Y
  let B (ν : Fin n → ℕ) :=
    schurTableauPolynomial ν (fun i => ‖X i‖) *
      schurTableauPolynomial ν (fun j => v*‖Y j‖)
  have hv₀ := zero_le_one.trans hv
  have H := cauchy_finite_omitted_degree_le T d Z (r+1) hv
    (fun ν hν => schur_degree_ge_of_omitted_rectangle ν (Finset.mem_filter.mp hν).2)
  have hB (ν : Fin n → ℕ) : 0 ≤ B ν :=
    mul_nonneg (schurTableauPolynomial_nonneg ν _ (fun i => norm_nonneg _))
      (schurTableauPolynomial_nonneg ν _ (fun j => mul_nonneg hv₀ (norm_nonneg _)))
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hv₀ _)))
  calc
    _ ≤ ∑ ν ∈ T, B ν := by
      apply Finset.sum_le_sum
      intro ν _
      dsimp only [Z, B]
      rw [norm_mul,schurTableauPolynomial_scale]
      have h := mul_le_mul
        (schurTableauPolynomial_norm_le ν X) (schurTableauPolynomial_norm_le ν Y)
        (norm_nonneg _) (schurTableauPolynomial_nonneg ν _ (fun _ => norm_nonneg _))
      have hh := mul_le_mul_of_nonneg_left h (pow_nonneg hv₀ (d ν))
      simpa only [d,mul_left_comm,mul_assoc] using hh
    _ ≤ ∑ ν ∈ S, B ν := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ν _ _ => hB ν)

#print axioms schur_degree_ge_of_omitted_rectangle
#print axioms schur_finite_omitted_rectangle_bound

end Nuttall
