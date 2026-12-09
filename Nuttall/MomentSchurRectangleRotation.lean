import Nuttall.MomentSchurTableauBasics
import Mathlib.Data.Fin.Rev

namespace Nuttall

open scoped BigOperators

/-- The complement of a shape in an n by r rectangle, before rotation. -/
abbrev SchurSkewRectangleCell {n : ℕ} (r : ℕ) (μ : Fin n → ℕ) :=
  {p : Fin n × Fin r // μ p.1 ≤ p.2.val}

/-- Row lengths of the complement after rotating the rectangle by 180 degrees. -/
def schurRotatedRectangleShape {n : ℕ} (r : ℕ) (μ : Fin n → ℕ) (i : Fin n) : ℕ :=
  r-μ i.rev

theorem schurRotatedRectangleShape_antitone {n r : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ) :
    Antitone (schurRotatedRectangleShape r μ) := by
  intro i j hij
  exact Nat.sub_le_sub_left (hμ (Fin.rev_le_rev.mpr hij)) _

/-- The grid rotation sends the skew cells bijectively to the cells
of the straight complement shape. -/
def schurRectangleCellRotation {n r : ℕ} (μ : Fin n → ℕ) :
    SchurSkewRectangleCell r μ ≃ SchurCell (schurRotatedRectangleShape r μ) where
  toFun p := ⟨p.val.1.rev, ⟨p.val.2.rev.val, by
    have H := p.property
    have hr := p.val.2.isLt
    simp only [schurRotatedRectangleShape,Fin.rev_rev,Fin.val_rev]
    omega⟩⟩
  invFun q := ⟨(q.1.rev, (⟨q.2.val, by
    have H := q.2.isLt
    unfold schurRotatedRectangleShape at H
    omega⟩ : Fin r).rev), by
    have H := q.2.isLt
    simp only [schurRotatedRectangleShape] at H
    simp only [Fin.val_rev]
    omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.rev_rev _
    · apply Fin.ext
      have H := p.val.2.isLt
      simp only [Fin.val_rev]
      omega
  right_inv q := by
    have h : q.1.rev.rev=q.1 := Fin.rev_rev _
    apply Sigma.ext h
    apply (Fin.heq_ext_iff (congrArg (schurRotatedRectangleShape r μ) h)).mpr
    have H := q.2.isLt
    unfold schurRotatedRectangleShape at H
    simp only [Fin.val_rev]
    omega

private theorem rotate_eq_row {n r : ℕ} (μ : Fin n → ℕ) (p : SchurSkewRectangleCell r μ) :
    (schurRectangleCellRotation μ p).1=p.val.1.rev := rfl

private theorem rotate_eq_col {n r : ℕ} (μ : Fin n → ℕ) (p : SchurSkewRectangleCell r μ) :
    (schurRectangleCellRotation μ p).2.val=r-(p.val.2.val+1) := rfl

private theorem unrotate_eq_row {n r : ℕ} (μ : Fin n → ℕ)
    (p : SchurCell (schurRotatedRectangleShape r μ)) :
    ((schurRectangleCellRotation μ).symm p).val.1=p.1.rev := rfl

private theorem unrotate_eq_col {n r : ℕ} (μ : Fin n → ℕ)
    (p : SchurCell (schurRotatedRectangleShape r μ)) :
    ((schurRectangleCellRotation μ).symm p).val.2.val=r-(p.2.val+1) := rfl

def SchurSkewRectangleSemistandard {n r m : ℕ} (μ : Fin n → ℕ)
    (F : SchurSkewRectangleCell r μ → Fin m) : Prop :=
  (∀ c d, c.val.1=d.val.1 → c.val.2≤d.val.2 → F c≤F d) ∧
  (∀ c d, c.val.2=d.val.2 → c.val.1<d.val.1 → F c<F d)

/-- Rotate cells and reverse the alphabet to preserve the direction
of both semistandard inequalities. -/
def schurRectangleFillingRotation {n r m : ℕ} (μ : Fin n → ℕ) :
    (SchurSkewRectangleCell r μ → Fin m) ≃
      (SchurCell (schurRotatedRectangleShape r μ) → Fin m) :=
  Equiv.arrowCongr (schurRectangleCellRotation μ) Fin.revPerm

theorem schurRectangleFillingRotation_preserves {n r m : ℕ} (μ : Fin n → ℕ)
    (F : SchurSkewRectangleCell r μ → Fin m) :
    SchurSkewRectangleSemistandard μ F ↔
      SchurSemistandard (schurRotatedRectangleShape r μ) (schurRectangleFillingRotation μ F) := by
  let E := schurRectangleCellRotation (r:=r) μ
  have hc (p : SchurCell (schurRotatedRectangleShape r μ)) : p.2.val<r := by
    have H := p.2.isLt
    unfold schurRotatedRectangleShape at H
    omega
  have hF (p : SchurCell (schurRotatedRectangleShape r μ)) :
      schurRectangleFillingRotation μ F p = (F (E.symm p)).rev := rfl
  constructor
  · intro H
    refine ⟨?_,?_⟩
    · intro c d hrow hcol
      simp only [hF,Fin.rev_le_rev]
      apply H.1 (E.symm d) (E.symm c)
      · rw [unrotate_eq_row, unrotate_eq_row, hrow]
      · simp only [E,Fin.le_def,unrotate_eq_col]
        omega
    · intro c d hcol hrow
      simp only [hF,Fin.rev_lt_rev]
      apply H.2 (E.symm d) (E.symm c)
      · apply Fin.ext
        simp only [E,unrotate_eq_col,hcol]
      · simpa only [E,unrotate_eq_row,Fin.rev_lt_rev] using hrow
  · intro H
    refine ⟨?_,?_⟩
    · intro c d hrow hcol
      have HH := H.1 (E d) (E c) (by simp only [E,rotate_eq_row,hrow]) (by
        simp only [E,rotate_eq_col]
        have HH : c.val.2.val≤d.val.2.val := hcol
        omega)
      simpa only [hF,Equiv.symm_apply_apply,Fin.rev_le_rev] using HH
    · intro c d hcol hrow
      have HH := H.2 (E d) (E c) (by simp only [E,rotate_eq_col,hcol]) (by
        simpa only [E,rotate_eq_row,Fin.rev_lt_rev] using hrow)
      simpa only [hF,Equiv.symm_apply_apply,Fin.rev_lt_rev] using HH

noncomputable def schurSkewRectangleTableaux {n : ℕ} (r : ℕ) (μ : Fin n → ℕ) (m : ℕ) :
    Finset (SchurSkewRectangleCell r μ → Fin m) := by
  classical
  exact Finset.univ.filter (SchurSkewRectangleSemistandard μ)

theorem mem_schurSkewRectangleTableaux {n r m : ℕ} (μ : Fin n → ℕ)
    (F : SchurSkewRectangleCell r μ → Fin m) :
    F ∈ schurSkewRectangleTableaux r μ m ↔ SchurSkewRectangleSemistandard μ F := by
  classical
  simp [schurSkewRectangleTableaux]

/-- This is the actual tableau reindexing used in the rectangular
identity. The reversal of the variable list is explicit; removing it
uses symmetry of the straight Schur polynomial. -/
theorem schurSkewRectangle_sum_eq_rotated {R : Type*} [CommSemiring R] {n r m : ℕ}
    (μ : Fin n → ℕ) (x : Fin m → R) :
    (∑ F ∈ schurSkewRectangleTableaux r μ m,
       ∏ p : SchurSkewRectangleCell r μ, x (F p)) =
    schurTableauPolynomial (schurRotatedRectangleShape r μ) (fun i => x i.rev) := by
  classical
  unfold schurTableauPolynomial
  apply Finset.sum_equiv (schurRectangleFillingRotation μ)
  · intro F
    simp only [mem_schurSkewRectangleTableaux,mem_schurTableaux]
    exact schurRectangleFillingRotation_preserves μ F
  · intro F _
    refine Fintype.prod_equiv (schurRectangleCellRotation μ) _ _ ?_
    intro p
    have hF : schurRectangleFillingRotation μ F (schurRectangleCellRotation μ p) =
        (F ((schurRectangleCellRotation μ).symm (schurRectangleCellRotation μ p))).rev := rfl
    simp only [hF,Equiv.symm_apply_apply,Fin.rev_rev]

#print axioms schurSkewRectangle_sum_eq_rotated

end Nuttall
