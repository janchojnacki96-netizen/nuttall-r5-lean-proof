import Nuttall.ComplementaryShiftedMinor
import Nuttall.FinBlockRotation
import Nuttall.UpperToeplitzConvolution
import Nuttall.ToeplitzDiagonalSigns
import Nuttall.ShiftedToeplitzBlock
import Mathlib.LinearAlgebra.Matrix.Block

namespace Nuttall

open Matrix

/-- Reciprocal formal coefficients and the complementary-minor identity
give the rectangular Toeplitz duality without invoking a Schur-function
identity. The range n≤r is the one needed in the density argument. -/
theorem reciprocalToeplitzMinor_eq {n r : ℕ} (hn : 0 < n) (hnr : n ≤ r)
    (a h : ℕ → ℝ) (ha : a 0 = 1)
    (hrec : ∀ k, upperToeplitzConvolution a (fun j => (-1:ℝ)^j*h j) k =
      if k=0 then 1 else 0) :
    (shiftedToeplitzBlock a n r).det = (shiftedToeplitzBlock h r n).det := by
  let M := upperToeplitz (r+n) a
  let U := upperToeplitz (r+n) (fun j => (-1:ℝ)^j*h j)
  let σ := finBlockRotation r n
  have inv : M*U = 1 := upperToeplitz_mul_eq_one_of_convolution _ _ _ hrec
  have hM : M.det = 1 := by
    have hu : M.IsUpperTriangular := by
      intro i j hij
      have h : j < i := hij
      simp [M,upperToeplitz,not_le_of_gt h]
    rw [Matrix.det_of_isUpperTriangular hu]
    simp [M,upperToeplitz,ha]
  have hA : M.submatrix (Fin.castAdd n) (σ ∘ Fin.castAdd n) =
      shiftedToeplitzBlock a n r := by
    ext i j
    simp only [M,upperToeplitz,Matrix.submatrix_apply,Function.comp_apply,Matrix.of_apply,
      shiftedToeplitzBlock,Fin.le_def,Fin.val_castAdd,σ,finBlockRotation_left]
  let D := Matrix.of (fun i j : Fin n => (-1:ℝ)^(i.val+j.val)*(shiftedToeplitzBlock h r n) i j)
  have hU : U.submatrix (σ ∘ Fin.natAdd r) (Fin.natAdd r) = (-1:ℝ)^r • D := by
    ext i j
    have hle : i.val ≤ r+j.val := by have hi := i.isLt; omega
    have hp : (-1:ℝ)^(r+j.val-i.val) = (-1:ℝ)^r * (-1:ℝ)^(i.val+j.val) := by
      calc
        _ = (-1:ℝ)^(r+j.val-i.val)*(-1:ℝ)^(i.val+i.val) := by
          rw [← two_mul, pow_mul]
          norm_num
        _ = _ := by
          rw [← pow_add,← pow_add]
          congr 1
          omega
    simp only [U,D,Matrix.submatrix_apply,Function.comp_apply,Matrix.of_apply,
      Matrix.smul_apply,smul_eq_mul,upperToeplitz,shiftedToeplitzBlock,
      Fin.le_def,Fin.val_natAdd,σ,finBlockRotation_right,if_pos hle,hp]
    ring
  have hs : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) = (-1:ℝ)^(r*n) :=
    finBlockRotation_sign r n hn
  have H := det_shiftedBlock_eq_complement M U inv σ
  rw [hA,hs,hM,mul_one,hU,Matrix.det_smul,Fintype.card_fin,← pow_mul,
    show D.det = (shiftedToeplitzBlock h r n).det from det_remove_toeplitz_entry_signs _] at H
  rw [← mul_assoc,← pow_add,← two_mul,pow_mul] at H
  simpa using H

#print axioms reciprocalToeplitzMinor_eq

end Nuttall
