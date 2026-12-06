import Nuttall.MomentSchurPairedLetters
import Mathlib.Data.Fin.Basic

namespace Nuttall

open scoped BigOperators

private theorem schurCell_eq_of_val_eq {n : ℕ} {shape : Fin n → ℕ}
    {p q : SchurCell shape} (hi : p.1.val=q.1.val) (hj : p.2.val=q.2.val) :
    p=q := by
  have H : p.1=q.1 := Fin.ext hi
  exact Sigma.ext H ((Fin.heq_ext_iff (congrArg shape H)).mpr hj)

private noncomputable def schurPairLowerPartner {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ)
    (p : {p : SchurCell shape // schurHasPairedBelow F k p}) :
    {q : SchurCell shape // schurHasPairedAbove F k q} := by
  classical
  let q := Classical.choose p.property.2
  obtain ⟨hr,hc,hval⟩ := Classical.choose_spec p.property.2
  exact ⟨q,hval,p.val,hr,hc.symm,p.property.1⟩

private noncomputable def schurPairUpperPartner {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ)
    (q : {q : SchurCell shape // schurHasPairedAbove F k q}) :
    {p : SchurCell shape // schurHasPairedBelow F k p} := by
  classical
  let p := Classical.choose q.property.2
  obtain ⟨hr,hc,hval⟩ := Classical.choose_spec q.property.2
  exact ⟨p,hval,q.val,hr,hc.symm,q.property.1⟩

private theorem schurPairLowerPartner_coordinates {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} {k : ℕ}
    (p : {p : SchurCell shape // schurHasPairedBelow F k p}) :
    (schurPairLowerPartner F k p).val.1.val=p.val.1.val+1 ∧
      (schurPairLowerPartner F k p).val.2.val=p.val.2.val :=
  ⟨(Classical.choose_spec p.property.2).1,(Classical.choose_spec p.property.2).2.1⟩

private theorem schurPairUpperPartner_coordinates {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} {k : ℕ}
    (q : {q : SchurCell shape // schurHasPairedAbove F k q}) :
    q.val.1.val=(schurPairUpperPartner F k q).val.1.val+1 ∧
      (schurPairUpperPartner F k q).val.2.val=q.val.2.val :=
  ⟨(Classical.choose_spec q.property.2).1,(Classical.choose_spec q.property.2).2.1⟩

/-- The two fixed classes of a Bender–Knuth move have equal
cardinality by the bijection within adjacent vertical pairs. -/
noncomputable def schurPairedCellsEquiv {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    {p : SchurCell shape // schurHasPairedBelow F k p} ≃
      {q : SchurCell shape // schurHasPairedAbove F k q} where
  toFun := schurPairLowerPartner F k
  invFun := schurPairUpperPartner F k
  left_inv p := by
    have H := schurPairLowerPartner_coordinates p
    have J := schurPairUpperPartner_coordinates (schurPairLowerPartner F k p)
    apply Subtype.ext
    apply schurCell_eq_of_val_eq
    · omega
    · exact J.2.trans H.2
  right_inv q := by
    have H := schurPairUpperPartner_coordinates q
    have J := schurPairLowerPartner_coordinates (schurPairUpperPartner F k q)
    apply Subtype.ext
    apply schurCell_eq_of_val_eq
    · omega
    · exact J.2.trans H.2

#print axioms schurPairedCellsEquiv

end Nuttall
