import Nuttall.LimitTwoTodaJetDerivatives
import Nuttall.LimitTwoMixedSchur
import Nuttall.LimitTwoTodaCurvatureIntegral

/-! Differentiated Desnanot–Jacobi: the exact Toda identity for
Hankel jet Wronskians. -/
namespace Nuttall.LimitTwo
open Matrix

private noncomputable def todaJetPrefix (p : ℕ) (g : ℕ → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin p) (Fin p) ℝ := fun i j => g (i.val+j.val) t

private noncomputable def borderU (p : ℕ) (g : ℕ → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin p) (Fin 2) ℝ := fun i j => g (i.val+(p+j.val)) t
private noncomputable def borderW (p : ℕ) (g : ℕ → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j => g ((p+i.val)+(p+j.val)) t

private theorem zero_todaJetBlock_apply (p : ℕ) (g : ℕ → ℝ → ℝ) (t : ℝ)
    (i j : Fin (p+1)) : todaJetBlock p 0 0 g t i j = g (i.val+j.val) t := by
  unfold todaJetBlock
  split_ifs <;> simp only [Nat.add_zero]

theorem todaJetBlock_condensation (p : ℕ) (g : ℕ → ℝ → ℝ) (t : ℝ)
    (hA : (todaJetPrefix p g t).det ≠ 0) :
    (todaJetPrefix p g t).det*(todaJetBlock (p+1) 0 0 g t).det =
      (todaJetBlock p 0 0 g t).det*(todaJetBlock p 1 1 g t).det -
      (todaJetBlock p 0 1 g t).det^2 := by
  let A := todaJetPrefix p g t
  let U := borderU p g t
  let W := borderW p g t
  let e : Fin p ⊕ Fin 2 ≃ Fin ((p+1)+1) := finSumFinEquiv
  have E : fromBlocks A U Uᵀ W =
      (todaJetBlock (p+1) 0 0 g t).submatrix e e := by
    ext (i|i) (j|j) <;>
      simp [A,U,W,e,todaJetPrefix,borderU,borderW,zero_todaJetBlock_apply,Matrix.submatrix_apply,
        finSumFinEquiv_apply_left,finSumFinEquiv_apply_right] <;>
      exact congrArg (fun k : ℕ => g k t) (by omega)
  have Hl (k : Fin p) : (finSumFinEquiv (Sum.inl k : Fin p ⊕ Fin 1)) ≠ Fin.last p := by
    intro h
    have H := congrArg Fin.val h
    simpa using (ne_of_lt k.isLt) H
  have hcast (k : Fin p) : Fin.castAdd 1 k ≠ Fin.last p := Hl k
  have Hr (k : Fin 1) : (finSumFinEquiv (Sum.inr k : Fin p ⊕ Fin 1)) = Fin.last p := by
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    exact Fin.ext (by simp)
  have S (i j : Fin 2) : mixedSingleBorder A U Uᵀ W i j =
      (todaJetBlock p i.val j.val g t).submatrix finSumFinEquiv finSumFinEquiv := by
    ext (r|r) (c|c) <;>
      simp only [mixedSingleBorder,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.submatrix_apply,
        Matrix.transpose_apply,id_eq,todaJetBlock,A,U,W,todaJetPrefix,borderU,borderW] <;>
      simp [Hl,Hr,hcast,finSumFinEquiv_apply_left] <;>
      exact congrArg (fun k : ℕ => g k t) (by omega)
  have H := mixedBorder_det_identity A U Uᵀ W hA
  rw [E,S 0 0,S 1 1,S 0 1,S 1 0,
    Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self,
    Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self] at H
  change _ = (todaJetBlock p 0 0 g t).det*(todaJetBlock p 1 1 g t).det -
    (todaJetBlock p 0 1 g t).det*(todaJetBlock p 1 0 g t).det at H
  rw [← todaJetBlock_transpose p 0 1,Matrix.det_transpose,← pow_two] at H
  exact H

/-- The exact differential Toda identity in the unsigned convention.
No positivity assumptions are required; only the central (p−1)-minor
must be nonzero, which the intended strict RR application supplies. -/
theorem wronskian_differential_toda (p : ℕ) (f : ℝ → ℝ)
    (hg : ∀ i t, HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i+1) f t) t)
    (t : ℝ) (hA : wronskian f p t ≠ 0) :
    wronskian f p t * wronskian f (p+2) t =
      wronskian f (p+1) t * deriv (deriv (wronskian f (p+1))) t -
        (deriv (wronskian f (p+1)) t)^2 := by
  let g := fun i => iteratedDeriv i f
  have E (k : ℕ) (x : ℝ) : (todaJetBlock k 0 0 g x).det = wronskian f (k+1) x := by
    unfold wronskian
    congr 1
    ext i j
    simp only [todaJetBlock,ite_self,Nat.add_zero,Matrix.of_apply,g]
  obtain ⟨H1,H2⟩ := todaJetBlock_hasDerivAt_twice p g hg t
  simp_rw [E] at H1 H2
  have hBase : (todaJetPrefix p g t).det = wronskian f p t := by
    unfold wronskian
    congr 1
  have H := todaJetBlock_condensation p g t (by rwa [hBase])
  rw [hBase,E,E,← H1.deriv,← H2.deriv] at H
  exact H

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.wronskian_differential_toda
