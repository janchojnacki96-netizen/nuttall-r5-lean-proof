import Nuttall.MomentSchurPhaseFiberVariance
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open scoped BigOperators Classical
open private phase_schurCountCells_or from Nuttall.MomentSchurPhasePairDifference

abbrev SchurPhaseFillings {n : ℕ} (shape : Fin n → ℕ) (m : ℕ) :=
  {F : SchurCell shape → Fin m // SchurSemistandard shape F}

noncomputable def schurPhaseFiberSkeleton {n m : ℕ} {shape : Fin n → ℕ}
    (k : ℕ) (F : SchurPhaseFillings shape m) (p : SchurCell shape) : Option (Fin m) :=
  if schurIsFreeAdjacentLetter F.val k p then none else some (F.val p)

theorem schurPhaseFiberSkeleton_eq_iff {n m : ℕ} {shape : Fin n → ℕ}
    (k : ℕ) (F G : SchurPhaseFillings shape m) :
    schurPhaseFiberSkeleton k G = schurPhaseFiberSkeleton k F ↔
      (∀ p, schurIsFreeAdjacentLetter G.val k p ↔ schurIsFreeAdjacentLetter F.val k p) ∧
        ∀ p, ¬schurIsFreeAdjacentLetter F.val k p → G.val p=F.val p := by
  constructor
  · intro h
    constructor
    · intro p
      have hp := congrFun h p
      by_cases hG : schurIsFreeAdjacentLetter G.val k p <;>
        by_cases hF : schurIsFreeAdjacentLetter F.val k p <;>
        simp_all [schurPhaseFiberSkeleton]
    · intro p hp
      have H := congrFun h p
      by_cases hG : schurIsFreeAdjacentLetter G.val k p
      · simp [schurPhaseFiberSkeleton,hG,hp] at H
      · simpa [schurPhaseFiberSkeleton,hG,hp] using H
  · rintro ⟨h₁,h₂⟩
    funext p
    have H := h₁ p
    by_cases h : schurIsFreeAdjacentLetter F.val k p
    · simp [schurPhaseFiberSkeleton,h,H.mpr h]
    · have hG : ¬schurIsFreeAdjacentLetter G.val k p := fun H' => h (H.mp H')
      rw [schurPhaseFiberSkeleton,schurPhaseFiberSkeleton,if_neg hG,if_neg h,h₂ p h]

noncomputable def schurPhaseSkeletonFiberEquiv {n m : ℕ} {shape : Fin n → ℕ}
    (k : ℕ) (F : SchurPhaseFillings shape m) :
    {G : SchurPhaseFillings shape m // schurPhaseFiberSkeleton k G = schurPhaseFiberSkeleton k F} ≃
      SchurAdjacentFiber F.val k where
  toFun G := ⟨G.val.val,G.val.property,(schurPhaseFiberSkeleton_eq_iff k F G.val).mp G.property⟩
  invFun G := ⟨⟨G.val,G.property.1⟩,(schurPhaseFiberSkeleton_eq_iff k F ⟨G.val,G.property.1⟩).mpr G.property.2⟩
  left_inv G := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv G := by apply Subtype.ext; rfl

theorem schurAdjacentFiber_count_total_eq {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} {k : ℕ} (G : SchurAdjacentFiber F k) :
    schurCountLetter G.val k + schurCountLetter G.val (k+1) =
      schurCountLetter F k+schurCountLetter F (k+1) := by
  have E : (fun p : SchurCell shape => (G.val p).val=k ∨ (G.val p).val=k+1) =
      (fun p : SchurCell shape => (F p).val=k ∨ (F p).val=k+1) := by
    funext p
    apply propext
    by_cases h : schurIsFreeAdjacentLetter F k p
    · exact iff_of_true ((G.property.2.1 p).mpr h).1 h.1
    · rw [G.property.2.2 p h]
  have hF := phase_schurCountCells_or (P:=fun p => (F p).val=k)
    (Q:=fun p => (F p).val=k+1) (fun _ a => by omega)
  have hG := phase_schurCountCells_or (P:=fun p => (G.val p).val=k)
    (Q:=fun p => (G.val p).val=k+1) (fun _ a => by omega)
  unfold schurCountLetter
  rw [← hG,← hF,E]

#print axioms schurPhaseSkeletonFiberEquiv
#print axioms schurAdjacentFiber_count_total_eq

end Nuttall
