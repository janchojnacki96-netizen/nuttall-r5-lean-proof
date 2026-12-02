import Nuttall.SchurParityReindex
import Nuttall.ShiftParityLayerCore

namespace Nuttall

open scoped Matrix.Norms.L2Operator

def schurOppositeEmbedding (l : ℕ) : SchurOpposite l ↪ Fin (l+1) :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- All indices of the center parity except the center belong to the
smaller leading square. Their offsets reverse parity in that square. -/
def schurSameOtherLeadingEmbedding (l : ℕ) : SchurSameOther l ↪ Fin l where
  toFun i := ⟨i.val.val, by
    have hi := i.val.isLt
    have hne : i.val.val ≠ l := fun h => i.property.2 (Fin.ext h)
    omega⟩
  inj' := by
    intro i j h
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun z : Fin l => z.val) h

private theorem parityCore_entry {M k p : ℕ} (d : ℝ) (i j : Fin k)
    (hi : (k-1-i.val)%2 = p) (hj : (k-1-j.val)%2 = p) :
    realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k) i j =
      shiftLayerParity M k p d i j := by
  have he : Even i.val ↔ Even j.val := by
    have hi' := i.isLt
    have hj' := j.isLt
    simp only [Nat.even_iff]
    omega
  rw [realMatrixSymmetricPart_shiftCore_parity]
  simp only [shiftLayerParity,Matrix.of_apply,hi,hj,and_self,ite_true,ite_eq_left he]

theorem norm_schurOppositeCore_le (M l : ℕ) (d : ℝ) :
    ‖(realMatrixSymmetricPart (shiftCore M (l+1) d * shiftSignMatrix (l+1))).submatrix
      (fun i : SchurOpposite l => i.val) (fun i : SchurOpposite l => i.val)‖ ≤
      ‖shiftLayerParity M (l+1) 1 d‖ := by
  let f := schurOppositeEmbedding l
  have h : (realMatrixSymmetricPart (shiftCore M (l+1) d * shiftSignMatrix (l+1))).submatrix
      f f = (shiftLayerParity M (l+1) 1 d).submatrix f f := by
    ext i j
    simp only [Matrix.submatrix_apply]
    apply parityCore_entry
    · have h₁ := i.property
      have h₂ := i.val.isLt
      change (l+1-1-i.val.val)%2 = 1
      omega
    · have h₁ := j.property
      have h₂ := j.val.isLt
      change (l+1-1-j.val.val)%2 = 1
      omega
  change ‖(realMatrixSymmetricPart (shiftCore M (l+1) d * shiftSignMatrix (l+1))).submatrix
    f f‖ ≤ _
  rw [h]
  exact norm_submatrix_le _ f

theorem norm_schurSameWithoutCenterCore_le (M l : ℕ) (d : ℝ) :
    ‖(realMatrixSymmetricPart (shiftCore M (l+1) d * shiftSignMatrix (l+1))).submatrix
      (fun i : SchurSameOther l => i.val) (fun i : SchurSameOther l => i.val)‖ ≤
      ‖shiftLayerParity M l 1 d‖ := by
  let f := schurSameOtherLeadingEmbedding l
  have H (i : SchurSameOther l) : (l-1-(f i).val)%2 = 1 := by
    have hi := i.property.1
    have hlt : i.val.val < l := (f i).isLt
    change (l-1-i.val.val)%2 = 1
    omega
  have h : (realMatrixSymmetricPart (shiftCore M (l+1) d * shiftSignMatrix (l+1))).submatrix
      (fun i : SchurSameOther l => i.val) (fun i : SchurSameOther l => i.val) =
        (shiftLayerParity M l 1 d).submatrix f f := by
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [← parityCore_entry d (f i) (f j) (H i) (H j)]
    rw [realMatrixSymmetricPart_shiftCore_parity,realMatrixSymmetricPart_shiftCore_parity]
    rfl
  rw [h]
  exact norm_submatrix_le _ f

#print axioms norm_schurOppositeCore_le
#print axioms norm_schurSameWithoutCenterCore_le

end Nuttall
