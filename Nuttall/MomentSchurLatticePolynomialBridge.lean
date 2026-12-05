import Nuttall.MomentSchurLatticeDeterminant
import Nuttall.MomentSchurRectangleCauchyExpansion
import Mathlib.Algebra.Polynomial.Coeff

namespace Nuttall

open scoped BigOperators Classical
open Polynomial

private theorem schurElementary_coeff_product {R : Type*} [CommSemiring R] {m : ℕ}
    (x : Fin m → R) (k : ℕ) :
    (∏ i, (1+C (x i)*X : R[X])).coeff k=schurElementary x (k:ℤ) := by
  classical
  have E (S : Finset (Fin m)) : (∏ i ∈ S, C (x i)*X : R[X]).coeff k =
      if S.card=k then schurPathWeight x S else 0 := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,← map_prod C,coeff_C_mul,coeff_X_pow]
    unfold schurPathWeight
    by_cases h : S.card=k
    · simp [h]
    · simp [h,Ne.symm h]
  calc
    _ = (∑ S : Finset (Fin m), ∏ i ∈ S,C (x i)*X : R[X]).coeff k := by
      conv_lhs => simp only [add_comm (1:R[X])]
      rw [Fintype.prod_add]
      simp only [Finset.prod_const_one,mul_one]
    _ = _ := by
      simp only [finsetSum_coeff,E]
      rw [← Finset.sum_filter]
      unfold schurElementary
      exact Finset.sum_subtype _ (by intro S; simp only [Finset.mem_filter,Finset.mem_univ,true_and,
        Int.natCast_inj]) _

private def schurConstantCells (n r : ℕ) :
    SchurCell (fun _ : Fin n => r) ≃ Fin n × Fin r where
  toFun p := (p.1,p.2)
  invFun p := ⟨p.1,p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

private def schurConstantFillings (n r m : ℕ) :
    {F : SchurCell (fun _ : Fin n => r) → Fin m // SchurSemistandard (fun _ => r) F} ≃
      SchurRectangleFillings n r m where
  toFun F := ⟨fun i j => F.val ⟨i,j⟩,by
    constructor
    · intro i j k hjk
      exact F.property.1 _ _ rfl hjk
    · intro j i k hik
      exact F.property.2 _ _ rfl hik⟩
  invFun F := ⟨fun p => F.val p.1 p.2,by
    constructor
    · intro p q hr hc
      dsimp only
      rw [hr]
      exact F.property.1 q.1 hc
    · intro p q hc hr
      dsimp only
      rw [show p.2=q.2 from Fin.ext hc]
      exact F.property.2 q.2 hr⟩
  left_inv F := by
    apply Subtype.ext
    funext p
    cases p
    rfl
  right_inv F := rfl

theorem schurTableauPolynomial_constant_eq_rectangle {R : Type*} [CommSemiring R] {m : ℕ}
    (x : Fin m → R) (n r : ℕ) :
    schurTableauPolynomial (fun _ : Fin n => r) x = schurRectangleTableauPolynomial n r x := by
  classical
  unfold schurTableauPolynomial schurRectangleTableauPolynomial
  rw [Finset.sum_subtype _ (mem_schurTableaux _)]
  refine Fintype.sum_equiv (schurConstantFillings n r m) _ _ ?_
  intro F
  exact Fintype.prod_equiv (schurConstantCells n r) _ _ (by intro p; rfl)

/-- Cauchy expansion of the normalized finite Toeplitz section,
with the elementary coefficients interpreted as those of the product
of its linear factors. This is purely algebraic, not a limit assertion. -/
theorem schurToeplitz_product_cauchyExpansion {K : Type*} [Field K] [CharZero K]
    {n r b : ℕ} (x : Fin n → K) (y : Fin b → K) (hx : ∀ i, x i≠0) :
    let v : Fin (n+b) → K := Fin.addCases x y
    let a : ℤ → K := fun k =>
      if k<0 then 0 else (∏ i, (1+C (v i)*X : K[X])).coeff k.toNat
    (Matrix.of (fun i j : Fin r => a ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)))).det =
      (∏ i, x i)^r *
        ∑ ν : SchurRectanglePartition n r,
          schurTableauPolynomial (schurPartitionShape ν) (fun i => (x i)⁻¹) *
            schurTableauPolynomial (schurPartitionShape ν) y := by
  classical
  dsimp only
  let v : Fin (n+b) → K := Fin.addCases x y
  have E (k : ℤ) :
      (if k<0 then 0 else (∏ i, (1+C (v i)*X : K[X])).coeff k.toNat) =
        schurElementary v k := by
    by_cases h : k<0
    · rw [if_pos h]
      symm
      unfold schurElementary
      apply Finset.sum_eq_zero
      intro S _
      have H := S.property
      omega
    · rw [if_neg h,schurElementary_coeff_product,Int.toNat_of_nonneg (le_of_not_gt h)]
  let c (k : ℤ) : K := if k<0 then 0 else
    (∏ i, (1+C (v i)*X : K[X])).coeff k.toNat
  have hc : c = schurElementary v := funext E
  change (Matrix.of (fun i j : Fin r => c ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)))).det = _
  rw [hc,schurToeplitzDet_eq_rectangle,schurTableauPolynomial_constant_eq_rectangle]
  exact schurRectangle_cauchyExpansion (r:=r) x y hx

#print axioms schurToeplitz_product_cauchyExpansion

end Nuttall
