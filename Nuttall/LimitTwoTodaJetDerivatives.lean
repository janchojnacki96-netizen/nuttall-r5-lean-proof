import Nuttall.LimitTwoMomentWronskian
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exact differentiation of Hankel jet determinants: first advance
the last column, then the last row. Earlier replacements are zero
because two columns/rows become equal. -/

namespace Nuttall.LimitTwo
open Matrix
open scoped BigOperators

/-- Differentiating a determinant is a sum of one-column replacements. -/
theorem determinant_hasDerivAt_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun x => A x i j) (A' i j) t) :
    HasDerivAt (fun x => (A x).det)
      (∑ j, ((A t).updateCol j (fun i => A' i j)).det) t := by
  classical
  have HP (σ : Equiv.Perm ι) :=
    HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ι)) (fun j _ => h (σ j) j)
  have H := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm ι)))
    (fun σ _ => (HP σ).const_mul ((↑(Equiv.Perm.sign σ) : ℝ)))
  have HX (x : ℝ) : (A x).det =
      ∑ σ : Equiv.Perm ι, ((↑(Equiv.Perm.sign σ) : ℝ)) * ∏ j, A x (σ j) j := Matrix.det_apply' _
  have HY (σ : Equiv.Perm ι) (j : ι) :
      (∏ i, (A t).updateCol j (fun k => A' k j) (σ i) i) =
        (∏ i ∈ (Finset.univ.erase j), A t (σ i) i)*A' (σ j) j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    · simp only [Matrix.updateCol_self]
      rw [mul_comm (A' (σ j) j)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)
  convert H using 1
  · funext x
    exact HX x
  · simp only [Matrix.det_apply',HY,smul_eq_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm

/-- A matrix of consecutive jets, optionally advancing only the last
row or last column. The unadvanced determinant is the standard
Hankel Wronskian. -/
noncomputable def todaJetBlock (p a b : ℕ) (g : ℕ → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin (p+1)) (Fin (p+1)) ℝ :=
  fun i j => g (i.val + (if i=Fin.last p then a else 0) +
    (j.val+(if j=Fin.last p then b else 0))) t

/-- With consecutive columns, the derivative replaces only the last
column, including when the last row has already been advanced. -/
theorem todaJetBlock_hasDerivAt_lastColumn (p a : ℕ) (g : ℕ → ℝ → ℝ) (t : ℝ)
    (hg : ∀ i, HasDerivAt (g i) (g (i+1) t) t) :
    HasDerivAt (fun x => (todaJetBlock p a 0 g x).det) (todaJetBlock p a 1 g t).det t := by
  let A := todaJetBlock p a 0 g
  let D : Matrix (Fin (p+1)) (Fin (p+1)) ℝ := fun i j =>
    g (i.val+(if i=Fin.last p then a else 0)+j.val+1) t
  have H := determinant_hasDerivAt_columns (A := A) (A' := D) (t := t) (by
    intro i j
    change HasDerivAt (fun x => (todaJetBlock p a 0 g x) i j) (D i j) t
    simpa only [todaJetBlock,D,ite_self,Nat.add_zero] using
      (hg (i.val+(if i=Fin.last p then a else 0)+j.val)))
  have E0 (j : Fin (p+1)) (hj : j ≠ Fin.last p) :
      ((A t).updateCol j (fun i => D i j)).det = 0 := by
    have hj' : j.val < p := by
      have H := j.isLt
      by_contra! h
      exact hj (Fin.ext (by simpa only [Fin.val_last] using (show j.val=p by omega)))
    let k : Fin (p+1) := ⟨j.val+1,by omega⟩
    have Hk : k ≠ j := by
      intro e
      have hval := congrArg Fin.val e
      dsimp [k] at hval
      omega
    have E (i : Fin (p+1)) : D i j=(A t) i k := by
      unfold D A todaJetBlock k
      simp only [ite_self,Nat.add_zero,Fin.val_mk]
      rfl
    simpa only [E] using Matrix.det_updateCol_eq_zero (M := A t) Hk
  have E1 : (A t).updateCol (Fin.last p) (fun i => D i (Fin.last p)) =
      todaJetBlock p a 1 g t := by
    ext i j
    by_cases hj : j=Fin.last p
    · subst j
      simp [Matrix.updateCol_self,D,todaJetBlock,Nat.add_assoc]
    · rw [Matrix.updateCol_ne hj]
      simp [A,todaJetBlock,hj]
  have EE : (∑ j, ((A t).updateCol j (fun i => D i j)).det) = (todaJetBlock p a 1 g t).det := by
    rw [Finset.sum_eq_single (Fin.last p) (fun j _ h => E0 j h) (by simp),E1]
  rwa [← EE]

theorem todaJetBlock_transpose (p a b : ℕ) (g : ℕ → ℝ → ℝ) (t : ℝ) :
    (todaJetBlock p a b g t)ᵀ = todaJetBlock p b a g t := by
  ext i j
  simp only [Matrix.transpose_apply,todaJetBlock]
  exact congrArg (fun k : ℕ => g k t) (Nat.add_comm _ _)

/-- Both exact derivatives required by the Toda determinant identity. -/
theorem todaJetBlock_hasDerivAt_twice (p : ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ i t, HasDerivAt (g i) (g (i+1) t) t) (t : ℝ) :
    HasDerivAt (fun x => (todaJetBlock p 0 0 g x).det) (todaJetBlock p 0 1 g t).det t ∧
    HasDerivAt (deriv (fun x => (todaJetBlock p 0 0 g x).det)) (todaJetBlock p 1 1 g t).det t := by
  let F := fun x => (todaJetBlock p 0 0 g x).det
  have H1 (x : ℝ) := todaJetBlock_hasDerivAt_lastColumn p 0 g x (fun i => hg i x)
  refine ⟨H1 t,?_⟩
  have E : deriv F = fun x => (todaJetBlock p 1 0 g x).det := by
    funext x
    rw [(show deriv F x=(todaJetBlock p 0 1 g x).det from (H1 x).deriv),
      ← todaJetBlock_transpose p 0 1,Matrix.det_transpose]
  change HasDerivAt (deriv F) _ t
  rw [E]
  exact todaJetBlock_hasDerivAt_lastColumn p 1 g t (fun i => hg i t)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.todaJetBlock_hasDerivAt_twice
