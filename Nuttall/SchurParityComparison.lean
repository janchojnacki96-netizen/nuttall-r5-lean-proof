import Nuttall.SchurParityReindex
import Nuttall.ShiftScalarSchur
import Nuttall.ShiftCoreNorm

namespace Nuttall

open scoped Matrix Matrix.Norms.L2Operator

/-- Apply the parity Schur tests directly to a comparison matrix on
the original Fin indices. The norm error is subtracted before reindexing. -/
theorem det_pos_of_parity_comparison {k : ℕ}
    (A C : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hc : C.transpose = C)
    (hpar : ∀ i j, i.val % 2 ≠ j.val % 2 → C i j = 0)
    {e e₁ O P F g₀ u N S : ℝ} (herr : ‖realMatrixSymmetricPart A-C‖ ≤ e₁)
    (hD : ‖(C-e₁ • (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)).submatrix
      (fun i : SchurOpposite k => i.val) (fun i : SchurOpposite k => i.val)-1‖ ≤ e+O)
    (hB : ‖(C-e₁ • (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)).submatrix
      (fun i : SchurSameOther k => i.val) (fun i : SchurSameOther k => i.val)-1‖ ≤ e+P)
    (hb : let b := fun i : SchurSameOther k => C i.val (Fin.last k)
      b ⬝ᵥ b ≤ (F+g₀)^2)
    (ha : 1-u/N+S ≤ C (Fin.last k) (Fin.last k))
    (hO : e+O < 1) (hδ : 0 < 1-e-P) (hF : 0 ≤ F+g₀)
    (htest : u/N+e₁-S+(F+g₀)^2/(1-e-P) < 1) :
    0 < A.det := by
  let E := schurParityEquiv k
  let X := C-e₁ • (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
  let A' := A.submatrix E E
  let C' := C.submatrix E E
  let D := X.submatrix (fun i : SchurOpposite k => i.val) (fun i : SchurOpposite k => i.val)
  let B := X.submatrix (fun i : SchurSameOther k => i.val) (fun i : SchurSameOther k => i.val)
  let b := fun i : SchurSameOther k => X i.val (Fin.last k)
  let a := X (Fin.last k) (Fin.last k)
  have hX : X.transpose = X := by
    simp only [X,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,hc]
  have hXp (i j : Fin (k+1)) (h : i.val%2 ≠ j.val%2) : X i j = 0 := by
    have hij : i ≠ j := fun H => h (congrArg (fun y : Fin (k+1) => y.val%2) H)
    simp [X,Matrix.one_apply,hij,hpar i j h]
  have hsplit := schurParity_submatrix_eq X hX hXp
  have hsplit' : X.submatrix E E =
      Matrix.fromBlocks D 0 0 (Matrix.fromBlocks B (Matrix.of (fun i _ => b i))
        (Matrix.of (fun _ j => b j)) (Matrix.of (fun _ _ => a))) := hsplit
  have hI : ((1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ).submatrix E E) = 1 := by
    ext i j
    simp [Matrix.submatrix_apply,Matrix.one_apply,E.injective.eq_iff]
  have hsplitI : X.submatrix E E = C'-e₁ • 1 := by
    change C.submatrix E E-e₁ • ((1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ).submatrix E E) =
      C.submatrix E E-e₁ • 1
    rw [hI]
  have hS : realMatrixSymmetricPart A' = (realMatrixSymmetricPart A).submatrix E E := by
    ext i j
    simp [A',realMatrixSymmetricPart,Matrix.submatrix_apply,mul_add]
  have hE : ‖realMatrixSymmetricPart A'-C'‖ ≤ e₁ := by
    rw [hS]
    change ‖(realMatrixSymmetricPart A-C).submatrix E E‖ ≤ e₁
    exact (norm_submatrix_le _ E.toEmbedding).trans herr
  have hQ (z : SchurOpposite k ⊕ (SchurSameOther k ⊕ Unit) → ℝ) :
      z ⬝ᵥ (Matrix.fromBlocks D 0 0 (Matrix.fromBlocks B (Matrix.of (fun i _ => b i))
        (Matrix.of (fun _ j => b j)) (Matrix.of (fun _ _ => a))) *ᵥ z) ≤
          z ⬝ᵥ (realMatrixSymmetricPart A' *ᵥ z) := by
    rw [← hsplit',hsplitI]
    exact quadraticLower_sub_one_of_symmetricPart_error_le hE z
  have hb' : b ⬝ᵥ b ≤ (F+g₀)^2 := by
    have hbc : b = fun i : SchurSameOther k => C i.val (Fin.last k) := by
      funext i
      simp [b,X,Matrix.one_apply,i.property.2]
    rwa [hbc]
  have ha' : 1-u/N+S-e₁ ≤ a := by
    simpa [a,X,Matrix.one_apply] using sub_le_sub_right ha e₁
  rw [← Matrix.det_submatrix_equiv_self E A]
  exact det_pos_of_symmetricPart_preprintParitySchur hD hO hδ hF hQ hB hb' ha' htest

#print axioms det_pos_of_parity_comparison

end Nuttall
