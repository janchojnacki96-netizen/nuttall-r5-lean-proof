import Nuttall.MomentSchurRectangleSplit
import Nuttall.MomentSchurSymmetry
import Mathlib.Data.Fintype.BigOperators

namespace Nuttall

open scoped BigOperators

/-- A rectangle's cells are the disjoint union of the first-alphabet
shape and its skew complement. -/
def schurRectangleCellsSum {n r : ℕ} (μ : Fin n → ℕ) (hwidth : ∀ i, μ i≤r) :
    (Fin n × Fin r) ≃ SchurCell μ ⊕ SchurSkewRectangleCell r μ where
  toFun p :=
    if h : p.2.val<μ p.1 then Sum.inl ⟨p.1,⟨p.2.val,h⟩⟩
    else Sum.inr ⟨p,Nat.le_of_not_gt h⟩
  invFun v := v.elim (fun p => (p.1,⟨p.2.val,p.2.isLt.trans_le (hwidth p.1)⟩)) Subtype.val
  left_inv p := by
    dsimp only
    split_ifs <;> rfl
  right_inv v := by
    rcases v with p|p
    · simp [p.2.isLt]
    · simp [not_lt_of_ge p.property]

/-- At a fixed partition the product weight factors exactly. -/
theorem schurRectangleMerge_weight {R : Type*} [CommMonoid R] {n r a b : ℕ}
    (μ : Fin n → ℕ) (hwidth : ∀ i, μ i≤r)
    (P : SchurCell μ → Fin a) (Q : SchurSkewRectangleCell r μ → Fin b)
    (x : Fin a → R) (y : Fin b → R) :
    (∏ p : Fin n × Fin r, Fin.addCases x y (schurRectangleMerge μ P Q p.1 p.2)) =
      (∏ p : SchurCell μ, x (P p))*(∏ p : SchurSkewRectangleCell r μ, y (Q p)) := by
  let e := schurRectangleCellsSum (r:=r) μ hwidth
  let w : SchurCell μ ⊕ SchurSkewRectangleCell r μ → R :=
    Sum.elim (fun p => x (P p)) (fun p => y (Q p))
  calc
    _ = ∏ p, w p := by
      refine Fintype.prod_equiv e _ _ ?_
      intro p
      change Fin.addCases x y (schurRectangleMerge μ P Q p.1 p.2)=
        w (if h : p.2.val<μ p.1 then Sum.inl ⟨p.1,⟨p.2.val,h⟩⟩
           else Sum.inr ⟨p,Nat.le_of_not_gt h⟩)
      unfold schurRectangleMerge
      split_ifs <;> simp only [w, Sum.elim_inl,Sum.elim_inr,Fin.addCases_left,Fin.addCases_right]
    _ = _ := Fintype.prod_sum_type w

/-- The skew complement sum is the straight complement Schur
polynomial, once its variable-list reversal is removed by symmetry. -/
theorem schurSkewRectangle_sum_eq_complement {R : Type*} [CommSemiring R] {n r m : ℕ}
    (μ : Fin n → ℕ) (hμ : Antitone μ) (x : Fin m → R) :
    (∑ F ∈ schurSkewRectangleTableaux r μ m,
       ∏ p : SchurSkewRectangleCell r μ, x (F p)) =
    schurTableauPolynomial (schurRotatedRectangleShape r μ) x := by
  rw [schurSkewRectangle_sum_eq_rotated,
      schurTableauPolynomial_reverse (schurRotatedRectangleShape_antitone hμ)]

#print axioms schurRectangleMerge_weight
#print axioms schurSkewRectangle_sum_eq_complement

end Nuttall
