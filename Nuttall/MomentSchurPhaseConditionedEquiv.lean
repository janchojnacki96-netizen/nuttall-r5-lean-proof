import Nuttall.MomentSchurPhaseBoxCorrelation
import Nuttall.MomentSchurCauchyPairWeights

namespace Nuttall

open scoped BigOperators

abbrev SchurPhaseConditionedBox {n m L : ℕ} (hn : n≤L+1) (r : ℕ) :=
  {u : Fin n × Fin m → Fin (r+1) //
    ∀ k, (schurGrowthTableauEquiv_rows hn (schurPhaseBoxMatrix u)).1.val k≤r}

abbrev SchurPhaseBoundedTableauPair (n m L r : ℕ) :=
  {P : SchurGrowthTableauPair n m L // ∀ k, P.1.val k≤r}

private theorem schurPhaseConditionedMatrix_injective (n m r : ℕ) :
    Function.Injective (@schurPhaseBoxMatrix n m r) := by
  intro u v h
  funext p
  apply Fin.ext
  exact congrFun (congrFun h p.1) p.2

private theorem schurPhaseBoundedTableauPair_cell_le {n m L r : ℕ} (hn : n≤L+1)
    (P : SchurPhaseBoundedTableauPair n m (L+1) r) (i : Fin n) (j : Fin m) :
    ((schurGrowthTableauEquiv_rows hn).symm P.val) i j ≤ r := by
  let w := (schurGrowthTableauEquiv_rows hn).symm P.val
  have H := schurGrowth_weight_le_firstRow w i j
  rw [← schurGrowthTableauEquiv_firstRow hn w] at H
  have hP : (schurGrowthTableauEquiv_rows hn) w = P.val := Equiv.apply_symm_apply _ _
  rw [hP] at H
  exact H.trans (P.property 0)

/-- Fitting the width-r rectangle bounds every matrix entry by r.
Consequently the finite box of side r+1, conditioned on the first
row, contains all the tableau weights in the normalized determinant. -/
noncomputable def schurPhaseConditionedBox_equiv_pairs {n m L : ℕ} (hn : n≤L+1) (r : ℕ) :
    SchurPhaseConditionedBox (m:=m) hn r ≃ SchurPhaseBoundedTableauPair n m (L+1) r where
  toFun u := ⟨schurGrowthTableauEquiv_rows hn (schurPhaseBoxMatrix u.val),u.property⟩
  invFun P := by
    let u : Fin n × Fin m → Fin (r+1) :=
      fun p => ⟨((schurGrowthTableauEquiv_rows hn).symm P.val) p.1 p.2,
        Nat.lt_succ_of_le (schurPhaseBoundedTableauPair_cell_le hn P p.1 p.2)⟩
    refine ⟨u,?_⟩
    have hu : schurPhaseBoxMatrix u = (schurGrowthTableauEquiv_rows hn).symm P.val := rfl
    rw [hu,Equiv.apply_symm_apply]
    exact P.property
  left_inv u := by
    apply Subtype.ext
    apply schurPhaseConditionedMatrix_injective
    change (schurGrowthTableauEquiv_rows hn).symm
      ((schurGrowthTableauEquiv_rows hn) (schurPhaseBoxMatrix u.val)) = schurPhaseBoxMatrix u.val
    exact Equiv.symm_apply_apply _ _
  right_inv P := by
    apply Subtype.ext
    exact Equiv.apply_symm_apply _ _

/-- On the conditioned finite box, the actual matrix monomial is
the product of the two tableau monomials, including complex weights. -/
theorem schurPhaseConditionedBox_weight {R : Type*} [CommMonoid R] {n m L : ℕ}
    (hn : n≤L+1) (r : ℕ) (x : Fin n → R) (y : Fin m → R)
    (u : SchurPhaseConditionedBox (m:=m) hn r) :
    let P := (schurPhaseConditionedBox_equiv_pairs hn r u).val
    (∏ c, x (P.2.1.val c))*(∏ c, y (P.2.2.val c)) =
      ∏ p : Fin n × Fin m, (x p.1*y p.2)^((u.val p).val) :=
  schurCauchyPair_matrix_weight hn x y (schurPhaseBoxMatrix u.val)

#print axioms schurPhaseConditionedBox_equiv_pairs
#print axioms schurPhaseConditionedBox_weight

end Nuttall
