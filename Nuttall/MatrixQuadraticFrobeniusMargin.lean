import Nuttall.MatrixQuadraticMargin
import Mathlib.Analysis.Real.Sqrt

namespace Nuttall

open scoped Matrix BigOperators
open Matrix

/-- Frobenius control of a quadratic perturbation, with no dimension
loss. In particular this does not use the row-sum operator norm. -/
theorem quadratic_lower_of_frobenius {ι : Type*} [Fintype ι]
    (E : Matrix ι ι ℝ) (x : ι → ℝ) :
    -(Real.sqrt (∑ i : ι × ι, (E i.1 i.2)^2))*(x ⬝ᵥ x) ≤
      x ⬝ᵥ (E *ᵥ x) := by
  have hx : 0 ≤ x ⬝ᵥ x := by
    unfold dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hxprod : (∑ ij : ι × ι, (x ij.1*x ij.2)^2) = (x ⬝ᵥ x)^2 := by
    rw [Fintype.sum_prod_type, pow_two]
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    simp [dotProduct,pow_two]
  have H := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι×ι))
      (fun ij => -E ij.1 ij.2) (fun ij => x ij.1*x ij.2)
  simp only [neg_sq,hxprod,Real.sqrt_sq hx] at H
  have E' : (∑ ij : ι × ι, -E ij.1 ij.2*(x ij.1*x ij.2)) = -(x ⬝ᵥ (E *ᵥ x)) := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [E'] at H
  linarith only [H]

/-- A strictly dominant positive quadratic part remains determinant
positive under any perturbation with smaller Frobenius norm. -/
theorem det_pos_of_quadratic_frobenius_margin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A E : Matrix ι ι ℝ) {μ : ℝ} (hA : ∀ x : ι → ℝ, μ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hμ : Real.sqrt (∑ i : ι × ι, (E i.1 i.2)^2) < μ) :
    0 < (A+E).det := by
  apply det_pos_of_quadratic_margin
  intro x hx0
  have hx : 0 < x ⬝ᵥ x := by
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx0 (funext h)
    unfold dotProduct
    exact (mul_self_pos.mpr hi).trans_le
      (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
  have H := mul_pos (sub_pos.mpr hμ) hx
  rw [Matrix.add_mulVec,dotProduct_add]
  linarith only [H,hA x,quadratic_lower_of_frobenius E x]

#print axioms det_pos_of_quadratic_frobenius_margin

end Nuttall
