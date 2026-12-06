import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! An additional moment row encodes the corrected Vandermonde of §4. -/
namespace Nuttall.LimitTwo
open Matrix
open scoped BigOperators

noncomputable def correctedVandermonde {p : ℕ} (u : Fin p → ℝ) (n : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => u i ^ j.val * (1 - u i / (n+j.val+1 : ℝ))

noncomputable def factorialMoment (n p : ℕ) (j : Fin (p+1)) : ℝ :=
  ((n+j.val).factorial : ℝ) / ((n+p).factorial : ℝ)

noncomputable def momentBorder {p : ℕ} (u : Fin p → ℝ) (a : Fin (p+1) → ℝ) :
    Matrix (Fin (p+1)) (Fin (p+1)) ℝ :=
  fun i j => Fin.lastCases (a j) (fun k : Fin p => u k ^ j.val) i

private noncomputable def correctionMatrix (p n : ℕ) : Matrix (Fin (p+1)) (Fin (p+1)) ℝ :=
  1 - Matrix.of (fun i j => Fin.lastCases 0
    (fun k : Fin p => if i = k.succ then (n+k.val+1 : ℝ)⁻¹ else 0) j)

private theorem correctionMatrix_det (p n : ℕ) :
    (correctionMatrix p n).det = 1 := by
  have H : (correctionMatrix p n).IsLowerTriangular := by
    intro i j
    change i < j → _
    refine Fin.lastCases ?_ (fun k => ?_) j
    · intro hij
      simp [correctionMatrix, Matrix.sub_apply, hij.ne]
    · intro hij
      have hne : i ≠ k.succ := by
        intro he
        have hh := Fin.val_fin_lt.mpr hij
        rw [he] at hh
        simp at hh
      simp [correctionMatrix, Matrix.sub_apply, hij.ne, hne]
  rw [Matrix.det_of_isLowerTriangular _ H]
  apply Finset.prod_eq_one
  intro i _
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [correctionMatrix, Matrix.sub_apply]
  · have hne : k.castSucc ≠ k.succ := by
      intro h
      have hh := congrArg Fin.val h
      simp at hh
    simp [correctionMatrix, Matrix.sub_apply, hne]

private theorem column_correction {p n : ℕ}
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (i : Fin (p+1)) (j : Fin p) :
    (A * correctionMatrix p n) i j.castSucc =
      A i j.castSucc - A i j.succ / (n+j.val+1 : ℝ) := by
  unfold correctionMatrix
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.lastCases_castSucc, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j.succ]
  · simp [div_eq_mul_inv]
  · intro j' _ hj'
    simp [hj']
  · simp

private theorem column_correction_last {p n : ℕ}
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (i : Fin (p+1)) :
    (A * correctionMatrix p n) i (Fin.last p) = A i (Fin.last p) := by
  unfold correctionMatrix
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
  simp [Matrix.mul_apply]

private theorem factorialMoment_succ (n p : ℕ) (j : Fin p) :
    factorialMoment n p j.succ / (n+j.val+1 : ℝ) = factorialMoment n p j.castSucc := by
  have h : (n+j.val+1 : ℝ) ≠ 0 := by positivity
  simp only [factorialMoment, Fin.val_succ, Fin.val_castSucc]
  rw [show n+(j.val+1) = n+j.val+1 by omega, Nat.factorial_succ]
  push_cast
  field_simp

/-- This algebraic equality holds for all nodes, including repetitions. -/
theorem correctedVandermonde_det_momentBorder {p : ℕ} (u : Fin p → ℝ) (n : ℕ) :
    (correctedVandermonde u n).det = (momentBorder u (factorialMoment n p)).det := by
  let A := momentBorder u (factorialMoment n p)
  let B := A * correctionMatrix p n
  have hb : B.det = A.det := by
    rw [Matrix.det_mul, correctionMatrix_det, mul_one]
  rw [← hb, Matrix.det_succ_row B (Fin.last p), Fin.sum_univ_castSucc]
  have hzero (j : Fin p) : B (Fin.last p) j.castSucc = 0 := by
    dsimp only [B]
    rw [column_correction]
    simp only [A, momentBorder, Fin.lastCases_last, factorialMoment_succ, sub_self]
  have hlast : B (Fin.last p) (Fin.last p) = 1 := by
    dsimp only [B]
    rw [column_correction_last]
    simp [A, momentBorder, factorialMoment, div_self (by positivity : ((n+p).factorial : ℝ) ≠ 0)]
  have hsub : B.submatrix (Fin.last p).succAbove (Fin.last p).succAbove =
      correctedVandermonde u n := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, B]
    rw [column_correction]
    simp only [A, momentBorder, correctedVandermonde, Fin.lastCases_castSucc,
      Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
  simp only [hzero, hlast, hsub, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
    Fin.val_last, mul_one]
  rw [show p+p=2*p by omega, pow_mul]
  norm_num

#print axioms correctedVandermonde_det_momentBorder
end Nuttall.LimitTwo
