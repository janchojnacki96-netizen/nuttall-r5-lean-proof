import Nuttall.LimitTwoMomentWronskian
import Nuttall.LimitTwoMixedSchur
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Exact Desnanot–Jacobi relation for the integrated-kernel moments. -/
namespace Nuttall.LimitTwo

open Matrix

private def outside (k : ℕ) (i : Fin 2) : ℕ := if i=0 then 0 else k+1

private def blockIndex (k : ℕ) (i : Fin k ⊕ Fin 2) : Fin (k+2) :=
  ⟨i.elim (fun j => j.val+1) (outside k), by
    rcases i with i|i
    · simp
    · simp [outside]
      split <;> omega⟩

private noncomputable def blockEquiv (k : ℕ) : Fin k ⊕ Fin 2 ≃ Fin (k+2) :=
  Equiv.ofBijective (blockIndex k) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp⟩
    intro i j h
    have H := congrArg Fin.val h
    rcases i with i|i <;> rcases j with j|j
    · congr
      apply Fin.ext
      simpa [blockIndex] using H
    · exfalso
      fin_cases j <;> simp [blockIndex, outside] at H; omega
    · exfalso
      fin_cases i <;> simp [blockIndex, outside] at H; omega
    · fin_cases i <;> fin_cases j <;> simp_all [blockIndex, outside])

private def singleEquiv (k : ℕ) (j : Fin 2) : Fin k ⊕ Fin 1 ≃ Fin (k+1) :=
  (finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k+1)).trans
    (if j=0 then finRotate (k+1) else Equiv.refl _)

private theorem single_idx (k : ℕ) (j : Fin 2) (i : Fin k ⊕ Fin 1) :
    i.elim (fun x => x.val+1) (fun _ => outside k j) =
      (singleEquiv k j i).val + j.val := by
  rcases i with i|i <;> fin_cases j
  · have E : (finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin 1)) = i.castSucc := rfl
    simp [singleEquiv, Equiv.trans_apply, E]
  · have E : (finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin 1)) = i.castSucc := rfl
    simp [singleEquiv, E]
  · have E : (finSumFinEquiv (Sum.inr i : Fin k ⊕ Fin 1)) = Fin.last k := by
      fin_cases i
      rfl
    simp [singleEquiv, Equiv.trans_apply, E, outside]
  · have E : (finSumFinEquiv (Sum.inr i : Fin k ⊕ Fin 1)) = Fin.last k := by
      fin_cases i
      rfl
    simp [singleEquiv, E, outside]

private noncomputable def lowerBlock (k s : ℕ) (t : ℝ) : Matrix (Fin 2) (Fin k) ℝ :=
  fun i j => psi (s+outside k i+(j.val+1)) t
private noncomputable def endBlock (k s : ℕ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => psi (s+outside k i+outside k j) t

/-- Condensation of consecutive Hankel blocks. The only required
nonvanishing is the central determinant; it follows from strict RR
in the desired application. -/
theorem psiMomentBlock_condensation (k s : ℕ) (t : ℝ)
    (hA : (psiMomentBlock k (s+2) t).det ≠ 0) :
    (psiMomentBlock k (s+2) t).det * (psiMomentBlock (k+2) s t).det =
      (psiMomentBlock (k+1) s t).det * (psiMomentBlock (k+1) (s+2) t).det -
        (psiMomentBlock (k+1) (s+1) t).det^2 := by
  let A := psiMomentBlock k (s+2) t
  let V := lowerBlock k s t
  let W := endBlock k s t
  have E : fromBlocks A Vᵀ V W =
      (psiMomentBlock (k+2) s t).submatrix (blockEquiv k) (blockEquiv k) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [A, V, W, blockEquiv, Equiv.ofBijective_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, blockIndex, Sum.elim_inl,
        Sum.elim_inr, psiMomentBlock, lowerBlock, endBlock] <;> congr 1 <;> omega
  have S (i j : Fin 2) : mixedSingleBorder A Vᵀ V W i j =
      (psiMomentBlock (k+1) (s+i.val+j.val) t).submatrix (singleEquiv k i) (singleEquiv k j) := by
    ext x y
    have hx := single_idx k i x
    have hy := single_idx k j y
    rcases x with x|x <;> rcases y with y|y <;>
      simp only [A, V, W, mixedSingleBorder, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Sum.elim_inl, Sum.elim_inr,
        psiMomentBlock, lowerBlock, endBlock, id_eq] at * <;> congr 1 <;> omega
  have hsym : (mixedSingleBorder A Vᵀ V W 0 1)ᵀ = mixedSingleBorder A Vᵀ V W 1 0 := by
    rw [S, S, transpose_submatrix]
    have H : (psiMomentBlock (k+1) (s+(0:Fin 2).val+(1:Fin 2).val) t)ᵀ =
        psiMomentBlock (k+1) (s+(1:Fin 2).val+(0:Fin 2).val) t := by
      ext i j
      simp only [Matrix.transpose_apply, psiMomentBlock]
      congr 1
      omega
    rw [H]
  have hcross : (mixedSingleBorder A Vᵀ V W 0 1).det *
      (mixedSingleBorder A Vᵀ V W 1 0).det = (psiMomentBlock (k+1) (s+1) t).det^2 := by
    rw [← hsym, Matrix.det_transpose, ← sq, ← sq_abs, S, Matrix.abs_det_submatrix_equiv_equiv,
      sq_abs]
    rfl
  have H := mixedBorder_det_identity A Vᵀ V W hA
  rw [hcross, E, Matrix.det_submatrix_equiv_self, S 0 0, S 1 1,
    Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self] at H
  have hidx : (s+(1:Fin 2).val+(1:Fin 2).val) = s+2 := by simp
  rw [hidx] at H
  exact H

#print axioms psiMomentBlock_condensation
end Nuttall.LimitTwo
