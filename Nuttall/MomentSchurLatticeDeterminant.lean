import Nuttall.MomentSchurLatticeColumnEquiv
import Nuttall.MomentSchurRectangleComplementPolynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Nuttall

open scoped BigOperators Classical

/-- Elementary symmetric coefficient as a sum over distinct chosen
letters. Negative subscripts give zero by an empty subtype. -/
noncomputable def schurElementary {R : Type*} [CommSemiring R] {m : ℕ}
    (x : Fin m → R) (k : ℤ) : R :=
  ∑ S : {S : Finset (Fin m) // (S.card:ℤ)=k}, schurPathWeight x S.val

abbrev SchurPathFromTo (m n : ℕ) {r : ℕ} (i j : Fin r) :=
  {S : Finset (Fin m) // schurPathHeight (schurPathSource i) S m=schurPathSource j+n}

private theorem schurPathFromTo_iff_card {m r n : ℕ} (i j : Fin r) (S : Finset (Fin m)) :
    schurPathHeight (schurPathSource i) S m=schurPathSource j+n ↔
      (S.card:ℤ)=(n:ℤ)+(i.val:ℤ)-(j.val:ℤ) := by
  rw [schurPathHeight_end]
  have hi := i.isLt
  have hj := j.isLt
  unfold schurPathSource
  omega

theorem schurElementary_eq_pathSum {R : Type*} [CommSemiring R] {m r n : ℕ}
    (x : Fin m → R) (i j : Fin r) :
    schurElementary x ((n:ℤ)+(i.val:ℤ)-(j.val:ℤ)) =
      ∑ S : SchurPathFromTo m n i j, schurPathWeight x S.val := by
  classical
  unfold schurElementary
  exact Fintype.sum_equiv
    (Equiv.subtypeEquivProp (funext fun S : Finset (Fin m) =>
      propext (schurPathFromTo_iff_card (n:=n) i j S).symm)) _ _
    (by intro S; rfl)

private def schurPathFamilyProductEquiv (m r n : ℕ) :
    (Σ σ : Equiv.Perm (Fin r), ∀ i : Fin r, SchurPathFromTo m n i (σ i)) ≃
      SchurPathFamily m r n where
  toFun p := ⟨(p.1,fun i => (p.2 i).val),fun i => (p.2 i).property⟩
  invFun F := ⟨F.val.1,fun i => ⟨F.val.2 i,F.property i⟩⟩
  left_inv p := by cases p; rfl
  right_inv F := by cases F; rfl

/-- The Leibniz expansion is exactly the signed path-family sum.
The entry M (σ i) i is e_(n+i−σ i), so no hidden transpose sign occurs. -/
theorem schurToeplitzDet_eq_path_sum {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m → R) (n r : ℕ) :
    (Matrix.of (fun i j : Fin r => schurElementary x ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)))).det =
      ∑ F : SchurPathFamily m r n,schurFamilySignedWeight x F := by
  classical
  rw [Matrix.det_apply']
  simp_rw [Matrix.of_apply,schurElementary_eq_pathSum,Fintype.prod_sum,Finset.mul_sum]
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (schurPathFamilyProductEquiv m r n) _ _ (by intro F; rfl)

/-- Dual Jacobi–Trudi in the rectangular case. The proof cancels
intersecting path families by an exact sign-reversing involution. -/
theorem schurToeplitzDet_eq_rectangle {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (x : Fin m → K) (n r : ℕ) :
    (Matrix.of (fun i j : Fin r => schurElementary x ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)))).det =
      schurTableauPolynomial (fun _ : Fin n => r) x := by
  classical
  rw [schurToeplitzDet_eq_path_sum,schurPathFamily_sum_eq_noncolliding,
    schurTableauPolynomial_eq_column_product_sum (fun _ _ _ => le_rfl) (fun _ => le_rfl)]
  exact Fintype.sum_equiv (schurNoncolliding_columns_equiv m r n) _ _ (by intro F; rfl)

#print axioms schurToeplitzDet_eq_path_sum
#print axioms schurToeplitzDet_eq_rectangle

end Nuttall
