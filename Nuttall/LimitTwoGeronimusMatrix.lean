import Nuttall.LimitTwoGeronimus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Nuttall.LimitTwo

open scoped Matrix BigOperators

/-- The shifted moment matrix of §7, in the manuscript's zero-based indices. -/
def shiftedMomentMatrix (h : ℕ → ℝ) (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j => h (i.val+1+j.val)

noncomputable def firstInverseColumn (h : ℕ → ℝ) (q : ℕ) : Fin q → ℝ :=
  (shiftedMomentMatrix h q)⁻¹ *ᵥ fun i => if i.val = 0 then 1 else 0

noncomputable def borderVector (h : ℕ → ℝ) (q : ℕ) : Fin q → ℝ :=
  (shiftedMomentMatrix h q)⁻¹ *ᵥ fun i => h i.val

private theorem shiftedMomentMatrix_mulVec (h : ℕ → ℝ) (q : ℕ)
    (u : Fin q → ℝ) (i : Fin q) :
    (shiftedMomentMatrix h q *ᵥ u) i = momentPair h (i.val+1) u := rfl

theorem firstInverseColumn_equations (h : ℕ → ℝ) (q : ℕ)
    (hnz : (shiftedMomentMatrix h q).det ≠ 0) :
    ∀ i < q, momentPair h (i+1) (firstInverseColumn h q) = if i = 0 then 1 else 0 := by
  intro i hi
  let j : Fin q := ⟨i,hi⟩
  have H : shiftedMomentMatrix h q *ᵥ firstInverseColumn h q =
      (fun j : Fin q => if j.val = 0 then 1 else 0) := by
    unfold firstInverseColumn
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hnz),
      Matrix.one_mulVec]
  simpa only [shiftedMomentMatrix_mulVec, j] using congrFun H j

theorem borderVector_equations (h : ℕ → ℝ) (q : ℕ)
    (hnz : (shiftedMomentMatrix h q).det ≠ 0) :
    ∀ i < q, momentPair h (i+1) (borderVector h q) = h i := by
  intro i hi
  let j : Fin q := ⟨i,hi⟩
  have H : shiftedMomentMatrix h q *ᵥ borderVector h q =
      (fun j : Fin q => h j.val) := by
    unfold borderVector
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hnz),
      Matrix.one_mulVec]
  simpa only [shiftedMomentMatrix_mulVec, j] using congrFun H j

noncomputable def borderPolynomialCoeffs (h : ℕ → ℝ) (q : ℕ) : Fin (q+1) → ℝ :=
  Fin.cases 1 (fun j => -borderVector h q j)

/-- Identity (7.2) with the actual inverse-column and border linear
systems, for any real moment sequence. Its remaining side conditions
are invertibility of both blocks and the nonzero constant difference. -/
theorem geronimus_identity_of_nonsingular_blocks (h : ℕ → ℝ) {q : ℕ} (hq : 0 < q)
    (hnz : (shiftedMomentMatrix h q).det ≠ 0)
    (hnzS : (shiftedMomentMatrix h (q+1)).det ≠ 0)
    (hd : columnDifference (firstInverseColumn h q) (firstInverseColumn h (q+1)) 0 ≠ 0) :
    borderPolynomialCoeffs h q =
      geronimusCorrection h (firstInverseColumn h q) (firstInverseColumn h (q+1)) := by
  apply geronimus_identity_of_first_columns h hq
    (firstInverseColumn h q) (firstInverseColumn h (q+1)) (borderPolynomialCoeffs h q)
    (firstInverseColumn_equations h q hnz) (firstInverseColumn_equations h (q+1) hnzS) hd
  · rfl
  · intro i hi
    have H := borderVector_equations h q hnz i hi
    unfold momentPair at *
    rw [Fin.sum_univ_succ]
    simp only [borderPolynomialCoeffs, Fin.cases_zero, Fin.cases_succ, Fin.val_zero,
      Nat.add_zero, Fin.val_succ, mul_one, mul_neg, Finset.sum_neg_distrib]
    have E : (∑ j : Fin q, h (i+(j.val+1)) * borderVector h q j) =
        ∑ j : Fin q, h (i+1+j.val) * borderVector h q j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show i+(j.val+1) = i+1+j.val by omega]
    rw [E, H, add_neg_cancel]
  · change Function.Injective (Matrix.mulVec (shiftedMomentMatrix h q))
    exact (Matrix.mulVec_injective_iff_isUnit (A := shiftedMomentMatrix h q)).mpr
      ((Matrix.isUnit_iff_isUnit_det (shiftedMomentMatrix h q)).mpr
        (isUnit_iff_ne_zero.mpr hnz))

#print axioms geronimus_identity_of_nonsingular_blocks

end Nuttall.LimitTwo
