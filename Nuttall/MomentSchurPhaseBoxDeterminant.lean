import Nuttall.MomentSchurPhaseConditionedEquiv
import Nuttall.MomentSchurLatticePolynomialBridge

namespace Nuttall

open scoped BigOperators
open Polynomial

private abbrev phaseFillings (a : ℕ) {n : ℕ} (μ : Fin n → ℕ) :=
  {F : SchurCell μ → Fin a // SchurSemistandard μ F}

private def phasePartitionBoundsEquiv (n r : ℕ) :
    {μ : {μ : Fin n → ℕ // Antitone μ} // ∀ i, μ.val i≤r} ≃ SchurRectanglePartition n r where
  toFun μ := ⟨fun i => ⟨μ.val.val i,Nat.lt_succ_of_le (μ.property i)⟩,
    fun _ _ h => μ.val.property h⟩
  invFun ν := ⟨⟨schurPartitionShape ν,schurPartitionShape_antitone ν⟩,
    schurPartitionShape_width ν⟩
  left_inv μ := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv ν := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl

private def phaseBoundedPairEquiv (n m r : ℕ) :
    SchurPhaseBoundedTableauPair n m n r ≃
      Σ μ : SchurRectanglePartition n r,
        phaseFillings n (schurPartitionShape μ) × phaseFillings m (schurPartitionShape μ) :=
  (Equiv.subtypeSigmaEquiv _ _).trans
    (Equiv.sigmaCongr (phasePartitionBoundsEquiv n r) (fun _ => Equiv.refl _))

private theorem phase_pair_sum {R : Type*} [CommSemiring R] {n m L : ℕ}
    (μ : Fin L → ℕ) (x : Fin n → R) (y : Fin m → R)
    [Fintype (phaseFillings n μ)] [Fintype (phaseFillings m μ)] :
    (∑ P : phaseFillings n μ × phaseFillings m μ,
      (∏ c, x (P.1.val c))*(∏ c, y (P.2.val c))) =
      schurTableauPolynomial μ x * schurTableauPolynomial μ y := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  unfold schurTableauPolynomial
  rw [Finset.sum_subtype _ (mem_schurTableaux _),
      Finset.sum_subtype _ (mem_schurTableaux _)]

/-- The determinant's finite Schur sum equals the conditioned
geometric-box monomial sum, including complex weights. -/
theorem schurPhaseConditionedBox_sum {R : Type*} [CommSemiring R] {n m : ℕ}
    (r : ℕ) (x : Fin (n+1) → R) (y : Fin m → R) :
    (∑ u : SchurPhaseConditionedBox (m:=m) (show n+1≤n+1 from le_rfl) r,
        ∏ p : Fin (n+1) × Fin m, (x p.1*y p.2)^((u.val p).val)) =
      ∑ μ : SchurRectanglePartition (n+1) r,
        schurTableauPolynomial (schurPartitionShape μ) x *
          schurTableauPolynomial (schurPartitionShape μ) y := by
  classical
  let e := (schurPhaseConditionedBox_equiv_pairs (m:=m) (show n+1≤n+1 from le_rfl) r).trans
    (phaseBoundedPairEquiv (n+1) m r)
  let W (p : Σ μ : SchurRectanglePartition (n+1) r,
      phaseFillings (n+1) (schurPartitionShape μ) × phaseFillings m (schurPartitionShape μ)) : R :=
    (∏ c, x (p.2.1.val c))*(∏ c, y (p.2.2.val c))
  calc
    _ = ∑ p, W p := by
      apply Fintype.sum_equiv e
      intro u
      exact (schurPhaseConditionedBox_weight (show n+1≤n+1 from le_rfl) r x y u).symm
    _ = _ := by
      rw [Fintype.sum_sigma W]
      apply Finset.sum_congr rfl
      intro μ _
      exact phase_pair_sum (schurPartitionShape μ) x y

/-- On finite linear factors the Toeplitz determinant, after
division by its prefix normalization, is the full conditional
matrix sum rather than an infinite formal series. -/
theorem schurToeplitz_normalized_eq_phaseBox {K : Type*} [Field K] [CharZero K]
    {n r b : ℕ} (x : Fin (n+1) → K) (y : Fin b → K) (hx : ∀ i, x i≠0) :
    let v : Fin (n+1+b) → K := Fin.addCases x y
    let a : ℤ → K := fun k =>
      if k<0 then 0 else (∏ i, (1+C (v i)*X : K[X])).coeff k.toNat
    let D := (Matrix.of (fun i j : Fin r => a (((n+1:ℕ):ℤ)+(j.val:ℤ)-(i.val:ℤ)))).det
    ((∏ i, x i)^r)⁻¹ * D =
       ∑ u : SchurPhaseConditionedBox (m:=b) (show n+1≤n+1 from le_rfl) r,
         ∏ p : Fin (n+1) × Fin b, ((x p.1)⁻¹*y p.2)^((u.val p).val) := by
  have H := schurToeplitz_product_cauchyExpansion (r:=r) x y hx
  dsimp only at H ⊢
  have hP : (∏ i, x i)^r ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hx i))
  rw [H,← mul_assoc,inv_mul_cancel₀ hP,one_mul,
    schurPhaseConditionedBox_sum r (fun i => (x i)⁻¹) y]

#print axioms schurPhaseConditionedBox_sum
#print axioms schurToeplitz_normalized_eq_phaseBox

end Nuttall
