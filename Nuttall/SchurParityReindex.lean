import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic

namespace Nuttall

abbrev SchurOpposite (k : ℕ) := {i : Fin (k+1) // i.val % 2 ≠ k % 2}
abbrev SchurSameOther (k : ℕ) :=
  {i : Fin (k+1) // i.val % 2 = k % 2 ∧ i ≠ Fin.last k}

/-- Place the opposite parity first, the same parity without the
center second, and the original last index at the end. -/
def schurParityEquiv (k : ℕ) : SchurOpposite k ⊕ (SchurSameOther k ⊕ Unit) ≃ Fin (k+1) where
  toFun
    | .inl i => i.val
    | .inr (.inl i) => i.val
    | .inr (.inr _) => Fin.last k
  invFun i :=
    if h : i.val % 2 = k % 2 then
      if hi : i = Fin.last k then .inr (.inr ()) else .inr (.inl ⟨i,h,hi⟩)
    else .inl ⟨i,h⟩
  left_inv := by
    rintro (⟨i,hi⟩ | (⟨i,hi,hn⟩ | ⟨⟩))
    · simp [hi]
    · simp [hi,hn]
    · simp
  right_inv := by
    intro i
    dsimp only
    split_ifs with h hi <;> simp_all

/-- The comparison matrix, assumed symmetric and parity-preserving,
has two diagonal parity blocks; the center of the second is last. -/
theorem schurParity_submatrix_eq {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hSym : A.transpose = A)
    (hParity : ∀ i j, i.val % 2 ≠ j.val % 2 → A i j = 0) :
    A.submatrix (schurParityEquiv k) (schurParityEquiv k) =
      Matrix.fromBlocks (A.submatrix Subtype.val Subtype.val) 0 0
        (Matrix.fromBlocks (A.submatrix Subtype.val Subtype.val)
          (Matrix.of fun (i : SchurSameOther k) (_ : Unit) => A i.val (Fin.last k))
          (Matrix.of fun (_ : Unit) (i : SchurSameOther k) => A i.val (Fin.last k))
          (Matrix.of fun (_ _ : Unit) => A (Fin.last k) (Fin.last k))) := by
  ext i j
  rcases i with ⟨i,hi⟩ | (⟨i,hi,hi'⟩ | ⟨⟩) <;>
    rcases j with ⟨j,hj⟩ | (⟨j,hj,hj'⟩ | ⟨⟩)
  all_goals simp only [Matrix.submatrix_apply,Matrix.fromBlocks,Matrix.of_apply,schurParityEquiv,
    Equiv.coe_fn_mk,Fin.val_last,Matrix.zero_apply]
  · rfl
  · exact hParity i j (fun h => hi (h.trans hj))
  · exact hParity i (Fin.last k) hi
  · exact hParity i j (fun h => hj (h.symm.trans hi))
  · rfl
  · rfl
  · exact hParity (Fin.last k) j (fun h => hj h.symm)
  · exact congrArg (fun M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ => M j (Fin.last k)) hSym
  · rfl

#print axioms schurParity_submatrix_eq

end Nuttall
