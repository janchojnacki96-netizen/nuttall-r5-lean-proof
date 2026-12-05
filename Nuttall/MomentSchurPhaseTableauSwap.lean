import Nuttall.MomentSchurPhaseConditionedEquiv
import Nuttall.MomentSchurPhasePairFiber
import Nuttall.MomentSchurAdjacentLetterCounts
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

noncomputable def schurPhaseBoundedPairSwap {n m L r k : ℕ} (hk : k+1<m) :
    SchurPhaseBoundedTableauPair n m L r ≃ SchurPhaseBoundedTableauPair n m L r := by
  let f (P : SchurPhaseBoundedTableauPair n m L r) : SchurPhaseBoundedTableauPair n m L r :=
    ⟨⟨P.val.1,P.val.2.1,⟨schurAdjacentLetterSwap P.val.2.2.val k hk,
      schurAdjacentLetterSwap_semistandard P.val.1.property P.val.2.2.property hk⟩⟩,P.property⟩
  have H (P : SchurPhaseBoundedTableauPair n m L r) : f (f P) = P := by
    obtain ⟨⟨μ,F,G⟩,hμ⟩ := P
    have H' := schurAdjacentLetterSwap_involutive_on_filling G.property hk
    have H'' : (⟨schurAdjacentLetterSwap (schurAdjacentLetterSwap G.val k hk) k hk,
        schurAdjacentLetterSwap_semistandard μ.property
          (schurAdjacentLetterSwap_semistandard μ.property G.property hk) hk⟩ :
        {F : SchurCell μ.val → Fin m // SchurSemistandard μ.val F}) = G := Subtype.ext H'
    simpa only [f,H'']
  exact ⟨f,f,H,H⟩

noncomputable def schurPhaseBoundedPairWeight {n m L r : ℕ}
    (x : Fin n → ℝ) (y : Fin m → ℝ) (P : SchurPhaseBoundedTableauPair n m L r) : ℝ :=
  (∏ c, x (P.val.2.1.val c))*(∏ c, y (P.val.2.2.val c))

noncomputable def schurPhaseBoundedPairDifference {n m L r : ℕ}
    (j : ℕ) (P : SchurPhaseBoundedTableauPair n m L r) : ℝ :=
  (schurCountLetter P.val.2.2.val j:ℝ)-(schurCountLetter P.val.2.2.val (j+1):ℝ)

theorem schurPhaseBoundedPairSwap_weight {n m L r k : ℕ} (hk : k+1<m)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (hy : y ⟨k,by omega⟩=y ⟨k+1,hk⟩)
    (P : SchurPhaseBoundedTableauPair n m L r) :
    schurPhaseBoundedPairWeight x y (schurPhaseBoundedPairSwap hk P) =
      schurPhaseBoundedPairWeight x y P := by
  let G : SchurAdjacentFiber P.val.2.2.val k :=
    ⟨schurAdjacentLetterSwap P.val.2.2.val k hk,
      schurAdjacentLetterSwap_semistandard P.val.1.property P.val.2.2.property hk,
      schurAdjacentLetterSwap_free_iff P.val.2.2.property hk,
      fun p hp => schurAdjacentLetterSwap_eq_of_fixed P.val.2.2.val hk hp⟩
  exact congrArg (fun w : ℝ => (∏ c, x (P.val.2.1.val c))*w)
    (schurAdjacentFiber_constant_weight hk G y hy)

theorem schurPhaseBoundedPairSwap_difference {n m L r k : ℕ} (hk : k+1<m)
    (P : SchurPhaseBoundedTableauPair n m L r) :
    schurPhaseBoundedPairDifference k (schurPhaseBoundedPairSwap hk P) =
      -schurPhaseBoundedPairDifference k P := by
  change (schurCountLetter (schurAdjacentLetterSwap P.val.2.2.val k hk) k:ℝ)-
    (schurCountLetter (schurAdjacentLetterSwap P.val.2.2.val k hk) (k+1):ℝ) = _
  rw [schurAdjacentLetterSwap_count_lower P.val.1.property P.val.2.2.property hk,
    schurAdjacentLetterSwap_count_higher P.val.2.2.property hk]
  unfold schurPhaseBoundedPairDifference
  ring

theorem schurPhaseBoundedPairSwap_difference_disjoint {n m L r k j : ℕ} (hk : k+1<m)
    (P : SchurPhaseBoundedTableauPair n m L r)
    (h₁ : j≠k) (h₂ : j≠k+1) (h₃ : j+1≠k) (h₄ : j+1≠k+1) :
    schurPhaseBoundedPairDifference j (schurPhaseBoundedPairSwap hk P) =
      schurPhaseBoundedPairDifference j P := by
  change (schurCountLetter (schurAdjacentLetterSwap P.val.2.2.val k hk) j:ℝ)-
    (schurCountLetter (schurAdjacentLetterSwap P.val.2.2.val k hk) (j+1):ℝ) = _
  rw [schurAdjacentLetterSwap_count_other hk h₁ h₂,schurAdjacentLetterSwap_count_other hk h₃ h₄]
  rfl

#print axioms schurPhaseBoundedPairSwap_weight
#print axioms schurPhaseBoundedPairSwap_difference
#print axioms schurPhaseBoundedPairSwap_difference_disjoint

end Nuttall
