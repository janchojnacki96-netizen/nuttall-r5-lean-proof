import Nuttall.MomentSchurRectangleMergeEquiv
import Nuttall.MomentSchurRectangleWeights
import Mathlib.Data.Fintype.BigOperators

namespace Nuttall

open scoped BigOperators Classical

/-- Tableau weight sum of a full rectangle in a single ordered alphabet. -/
noncomputable def schurRectangleTableauPolynomial {R : Type*} [CommSemiring R]
    (n r : ℕ) {m : ℕ} (x : Fin m → R) : R :=
  ∑ F : SchurRectangleFillings n r m, ∏ p : Fin n × Fin r, x (F.val p.1 p.2)

/-- A full rectangle splits over two alphabets into an arbitrary
subpartition and its 180-degree-rotated complement. This theorem
does not identify the finite sum with a Toeplitz determinant. -/
theorem schurRectangle_branching {R : Type*} [CommSemiring R] {a b : ℕ}
    (n r : ℕ) (x : Fin a → R) (y : Fin b → R) :
    schurRectangleTableauPolynomial n r (Fin.addCases x y) =
      ∑ μ : SchurRectanglePartition n r,
        schurTableauPolynomial (schurPartitionShape μ) x *
          schurTableauPolynomial (schurRotatedRectangleShape r (schurPartitionShape μ)) y := by
  classical
  let e := @schurRectangleMergeEquiv n r a b
  let W (F : SchurRectangleFillings n r (a+b)) : R :=
    ∏ p : Fin n × Fin r, Fin.addCases x y (F.val p.1 p.2)
  change (∑ F, W F) = _
  calc
    _ = ∑ s, W (e s) := by
      exact (Fintype.sum_equiv e (fun s => W (e s)) W (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sigma (fun s : SchurRectangleSplits n r a b => W (e s))]
      apply Finset.sum_congr rfl
      intro μ _
      let ν := schurPartitionShape μ
      let S := {P : SchurCell ν → Fin a // SchurSemistandard ν P}
      let T := {Q : SchurSkewRectangleCell r ν → Fin b // SchurSkewRectangleSemistandard ν Q}
      have H (P : S) (Q : T) : W (e ⟨μ,P,Q⟩) =
          (∏ p, x (P.val p))*(∏ p, y (Q.val p)) :=
        schurRectangleMerge_weight ν (schurPartitionShape_width μ) P.val Q.val x y
      change (∑ z : S × T, W (e ⟨μ,z⟩)) = _
      rw [Fintype.sum_prod_type]
      simp_rw [H,← Finset.mul_sum]
      rw [← Finset.sum_mul]
      congr 1
      · exact (Finset.sum_subtype (schurTableaux ν a) (mem_schurTableaux ν)
          (fun P => ∏ p, x (P p))).symm
      · rw [← schurSkewRectangle_sum_eq_complement ν (schurPartitionShape_antitone μ)]
        exact (Finset.sum_subtype (schurSkewRectangleTableaux r ν b)
          (mem_schurSkewRectangleTableaux ν) (fun Q => ∏ p, y (Q p))).symm

#print axioms schurRectangle_branching

end Nuttall
