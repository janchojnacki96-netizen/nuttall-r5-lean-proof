import Nuttall.MomentSchurColumnTableauRead

namespace Nuttall

open scoped BigOperators

theorem schurRotatedRectangleShape_twice {n r : ℕ} (μ : Fin n → ℕ)
    (hwidth : ∀ i, μ i≤r) :
    schurRotatedRectangleShape r (schurRotatedRectangleShape r μ)=μ := by
  funext i
  simp only [schurRotatedRectangleShape,Fin.rev_rev]
  have hw := hwidth i
  omega

private theorem schurColumnTableaux_cast_val {n r m : ℕ} {μ ν : Fin n → ℕ}
    (h : μ=ν) (C : SchurColumnTableaux r m μ) :
    (cast (congrArg (fun v => SchurColumnTableaux r m v) h) C).val=C.val := by
  subst ν
  rfl

/-- Complement-and-reverse-columns is a bijection between the two
straight partition tableau sets. -/
def schurColumnComplementEquiv {n r : ℕ} (μ : Fin n → ℕ) (hwidth : ∀ i, μ i≤r) :
    SchurColumnTableaux r n μ ≃ SchurColumnTableaux r n (schurRotatedRectangleShape r μ) where
  toFun := schurColumnTableaux_complement
  invFun C := cast (congrArg (fun v => SchurColumnTableaux r n v)
    (schurRotatedRectangleShape_twice μ hwidth)) (schurColumnTableaux_complement C)
  left_inv C := by
    apply Subtype.ext
    rw [schurColumnTableaux_cast_val (schurRotatedRectangleShape_twice μ hwidth)
      (schurColumnTableaux_complement (schurColumnTableaux_complement C))]
    funext j
    simp only [schurColumnTableaux_complement,Fin.rev_rev,compl_compl]
  right_inv C := by
    apply Subtype.ext
    funext j
    let h := schurRotatedRectangleShape_twice μ hwidth
    change ((cast (congrArg (fun v => SchurColumnTableaux r n v) h)
      (schurColumnTableaux_complement C)).val j.rev)ᶜ=C.val j
    rw [schurColumnTableaux_cast_val h (schurColumnTableaux_complement C)]
    simp only [schurColumnTableaux_complement,Fin.rev_rev,compl_compl]

theorem schurColumnComplementEquiv_val {n r : ℕ} {μ : Fin n → ℕ} (hwidth : ∀ i, μ i≤r)
    (C : SchurColumnTableaux r n μ) (j : Fin r) :
    (schurColumnComplementEquiv μ hwidth C).val j=(C.val j.rev)ᶜ := rfl

#print axioms schurColumnComplementEquiv

end Nuttall
