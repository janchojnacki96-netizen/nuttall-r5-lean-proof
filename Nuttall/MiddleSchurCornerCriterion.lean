import Nuttall.SchurParityComparison
import Nuttall.ShiftSchurComparisonEstimate
import Nuttall.ShiftedMomentWronskianReduction

namespace Nuttall

open Polynomial
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-- Turn the exact comparison and the three §4.4 numerical inequalities
into the missing zero-deficit shifted Wronskian sign. The diagonal is
the signed Legendre sum itself; its sign is not discarded. -/
theorem shiftedMomentWronskian_pos_of_middleSchur_comparison
    {l K : ℕ} {u : ℝ} (hu : 0 < u) (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    {e e₁ O P F g₀ : ℝ} :
    let A := summedCorrectedShiftCore (2*l) (l+1) u * shiftSignMatrix (l+1)
    let C := shiftSchurComparison (2*l) (l+1) K u
    let X := C-e₁ • (1 : Matrix (Fin (l+1)) (Fin (l+1)) ℝ)
    let b := fun i : SchurSameOther l => C i.val (Fin.last l)
    let S := ∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹ *
      aeval ((thetaKnot n/u)^2) (shiftedLegendre l)
    ‖realMatrixSymmetricPart A-C‖ ≤ e₁ →
    ‖X.submatrix (fun i : SchurOpposite l => i.val) (fun i : SchurOpposite l => i.val)-1‖ ≤ e+O →
    ‖X.submatrix (fun i : SchurSameOther l => i.val) (fun i : SchurSameOther l => i.val)-1‖ ≤ e+P →
    b ⬝ᵥ b ≤ (F+g₀)^2 →
    e+O < 1 → 0 < 1-e-P → 0 ≤ F+g₀ →
    u/((2:ℝ)*l+1)+e₁-S+(F+g₀)^2/(1-e-P) < 1 →
    0 < shiftedMomentWronskian (l+1) (l+1) u := by
  intro A C X b S herr hD hB hb hO hδ hF htest
  have hsym (B : Matrix (Fin (l+1)) (Fin (l+1)) ℝ) :
      (realMatrixSymmetricPart B).transpose = realMatrixSymmetricPart B := by
    ext i j
    simp only [realMatrixSymmetricPart,Matrix.transpose_apply,Matrix.smul_apply,
      Matrix.add_apply,smul_eq_mul]
    ring
  have hc : C.transpose = C := hsym _
  have hpar (i j : Fin (l+1)) (h : i.val%2 ≠ j.val%2) : C i j = 0 := by
    apply shiftSchurComparison_cross_parity_zero
    simp only [Nat.even_iff]
    omega
  have hdiag : 1-u/((2:ℝ)*l+1)+S ≤ C (Fin.last l) (Fin.last l) := by
    exact (firstCorrected_add_uncorrected_central_diag l K u).symm.le
  have hdet : 0 < A.det :=
    det_pos_of_parity_comparison A C hc hpar herr hD hB hb hdiag hO hδ hF htest
  apply (shiftedMomentWronskian_pos_iff le_rfl hu hno).2
  rw [show (l+1)+(l+1)-2 = 2*l by omega]
  have hsign : (shiftSignMatrix (l+1)).det = (-1:ℝ)^((l+1)*(l+1-1)/2) := by
    rw [shiftSignMatrix, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id]
  rw [show A = summedCorrectedShiftCore (2*l) (l+1) u * shiftSignMatrix (l+1) from rfl,
    Matrix.det_mul,hsign] at hdet
  exact (by simpa only [mul_comm] using hdet)

#print axioms shiftedMomentWronskian_pos_of_middleSchur_comparison

end Nuttall
