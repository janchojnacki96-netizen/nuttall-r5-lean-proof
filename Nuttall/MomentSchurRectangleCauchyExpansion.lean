import Nuttall.MomentSchurRectangleBranching
import Nuttall.MomentSchurRectangleComplementPolynomial

namespace Nuttall

open scoped BigOperators Classical

/-- Rotated complementation preserves the set of partitions inside
the same rectangle. -/
def schurRectanglePartitionComplement {n r : ℕ} (μ : SchurRectanglePartition n r) :
    SchurRectanglePartition n r :=
  ⟨fun i => ⟨schurRotatedRectangleShape r (schurPartitionShape μ) i,
      Nat.lt_succ_of_le (Nat.sub_le ..)⟩,
    schurRotatedRectangleShape_antitone (schurPartitionShape_antitone μ)⟩

theorem schurPartitionShape_complement {n r : ℕ} (μ : SchurRectanglePartition n r) :
    schurPartitionShape (schurRectanglePartitionComplement μ) =
      schurRotatedRectangleShape r (schurPartitionShape μ) := rfl

/-- Taking the rotated complement twice gives the original partition. -/
def schurRectanglePartitionComplementPerm (n r : ℕ) :
    Equiv.Perm (SchurRectanglePartition n r) :=
  Function.Involutive.toPerm schurRectanglePartitionComplement (by
    intro μ
    apply Subtype.ext
    funext i
    apply Fin.ext
    change schurPartitionShape (schurRectanglePartitionComplement
      (schurRectanglePartitionComplement μ)) i=schurPartitionShape μ i
    rw [schurPartitionShape_complement,schurPartitionShape_complement,
      schurRotatedRectangleShape_twice _ (schurPartitionShape_width μ)])

/-- Finite rectangular expansion used before the Cauchy tail bound.
It is an identity of actual Schur tableau polynomials, with no
distinctness assumption on the variables. Relating the full
rectangle to the preprint's determinant is a separate theorem. -/
theorem schurRectangle_cauchyExpansion {K : Type*} [Field K] {n r b : ℕ}
    (x : Fin n → K) (y : Fin b → K) (hx : ∀ i, x i≠0) :
    schurRectangleTableauPolynomial n r (Fin.addCases x y) =
      (∏ i, x i)^r *
        ∑ ν : SchurRectanglePartition n r,
          schurTableauPolynomial (schurPartitionShape ν) (fun i => (x i)⁻¹) *
            schurTableauPolynomial (schurPartitionShape ν) y := by
  classical
  rw [schurRectangle_branching,Finset.mul_sum]
  refine Fintype.sum_equiv (schurRectanglePartitionComplementPerm n r) _ _ ?_
  intro μ
  rw [schurTableauPolynomial_rectangle_complement (schurPartitionShape_antitone μ)
      (schurPartitionShape_width μ) x hx]
  change ((∏ i, x i)^r * schurTableauPolynomial
      (schurRotatedRectangleShape r (schurPartitionShape μ)) (fun i => (x i)⁻¹)) * _ =
    (∏ i, x i)^r * (schurTableauPolynomial
      (schurPartitionShape (schurRectanglePartitionComplement μ)) (fun i => (x i)⁻¹) *
        schurTableauPolynomial (schurPartitionShape (schurRectanglePartitionComplement μ)) y)
  rw [schurPartitionShape_complement,mul_assoc]

#print axioms schurRectangle_cauchyExpansion

end Nuttall
