import Nuttall.MomentSchurColumnComplementEquiv
import Mathlib.Data.Fintype.BigOperators

namespace Nuttall

open scoped BigOperators Classical

/-- Write a Schur polynomial using its equivalent column-set representation. -/
theorem schurTableauPolynomial_eq_column_product_sum {R : Type*} [CommSemiring R]
    {n r m : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ) (hwidth : ∀ i, μ i≤r)
    (x : Fin m → R) :
    schurTableauPolynomial μ x =
      ∑ C : SchurColumnTableaux r m μ, ∏ j : Fin r, ∏ i ∈ C.val j, x i := by
  classical
  unfold schurTableauPolynomial
  rw [Finset.sum_subtype (schurTableaux μ m) (mem_schurTableaux μ)]
  let E := schurColumnTableauEquiv (m:=m) hμ hwidth
  refine (Fintype.sum_equiv E.symm _ _ ?_).symm
  intro C
  exact (schurColumnTableauFill_weight hμ hwidth C x).symm

/-- Complement-and-reverse-columns multiplies the inverted-variable
weight by the complete alphabet product to the rectangle's width. -/
theorem schurColumnComplement_weight {R : Type*} [CommGroupWithZero R] {n r : ℕ}
    {μ : Fin n → ℕ} (hwidth : ∀ i, μ i≤r) (x : Fin n → R) (hx : ∀ i, x i≠0)
    (C : SchurColumnTableaux r n μ) :
    (∏ j : Fin r, ∏ i ∈ C.val j, x i) =
      (∏ i, x i)^r *
        (∏ j : Fin r, ∏ i ∈ (schurColumnComplementEquiv μ hwidth C).val j, (x i)⁻¹) := by
  have E (j : Fin r) := schurColumnProduct_eq_complement (C.val j) x hx
  calc
    _ = ∏ j : Fin r, (∏ i, x i)*(∏ i ∈ (C.val j)ᶜ, (x i)⁻¹) :=
      Finset.prod_congr rfl (fun j _ => E j)
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      simp_rw [schurColumnComplementEquiv_val]
      apply congrArg (fun p : R => (∏ i, x i)^r * p)
      refine Fintype.prod_equiv Fin.revPerm _ _ ?_
      intro j
      change (∏ i ∈ (C.val j)ᶜ, (x i)⁻¹) =
        ∏ i ∈ (C.val j.rev.rev)ᶜ, (x i)⁻¹
      rw [Fin.rev_rev]

/-- Rectangular complementation with (n) nonzero variables.
This supplies the (P^r) factor in the manuscript's Schur formula
without a quotient by a Vandermonde or a distinctness hypothesis. -/
theorem schurTableauPolynomial_rectangle_complement {K : Type*} [Field K]
    {n r : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ) (hwidth : ∀ i, μ i≤r)
    (x : Fin n → K) (hx : ∀ i, x i≠0) :
    schurTableauPolynomial μ x =
      (∏ i, x i)^r *
        schurTableauPolynomial (schurRotatedRectangleShape r μ) (fun i => (x i)⁻¹) := by
  classical
  rw [schurTableauPolynomial_eq_column_product_sum hμ hwidth,
    schurTableauPolynomial_eq_column_product_sum (schurRotatedRectangleShape_antitone hμ)
      (fun i => Nat.sub_le ..),Finset.mul_sum]
  exact Fintype.sum_equiv (schurColumnComplementEquiv μ hwidth) _ _
    (schurColumnComplement_weight hwidth x hx)

#print axioms schurTableauPolynomial_rectangle_complement

end Nuttall
