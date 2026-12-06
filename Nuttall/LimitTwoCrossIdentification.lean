import Nuttall.LimitTwoBorderIdentification

/-! Arrange the cross-border matrix in the order of the Schur identity. -/
namespace Nuttall.LimitTwo

open Set Matrix

noncomputable def crossU (N : ℕ) (f : ℝ → ℝ) (a y : ℝ) : Matrix (Fin N) (Fin 2) ℝ :=
  Matrix.of fun i j => Fin.cases (hankelJetNext N f a i)
    (fun _ => iteratedDeriv i.val f (a+y)) j

noncomputable def crossV (N : ℕ) (f : ℝ → ℝ) (a x : ℝ) : Matrix (Fin 2) (Fin N) ℝ :=
  Matrix.of fun i j => Fin.cases (iteratedDeriv j.val f (a+x))
    (fun _ => iteratedDeriv (N+j.val) f a) i

noncomputable def crossW (N : ℕ) (f : ℝ → ℝ) (a x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => Fin.cases
    (Fin.cases (iteratedDeriv N f (a+x)) (fun _ => f (a+x+y)) j)
    (fun _ => Fin.cases (iteratedDeriv (N+N) f a) (fun _ => iteratedDeriv N f (a+y)) j) i

noncomputable def schurCrossJet (N : ℕ) (f : ℝ → ℝ) (a x y : ℝ) :
    Matrix (Fin N ⊕ Fin 2) (Fin N ⊕ Fin 2) ℝ :=
  fromBlocks (hankelJet N f a) (crossU N f a y) (crossV N f a x) (crossW N f a x y)

noncomputable def sortedCrossJet (N : ℕ) (f : ℝ → ℝ) (a x y : ℝ) :
    Matrix (Fin (N+2)) (Fin (N+2)) ℝ :=
  (borderedJets f a (fun _ => x) (fun _ => y)).submatrix (fixedFirst (N+1)) (fixedLast (N+1))

private theorem p_succAbove_cast (N : ℕ) (k : Fin N) :
    (Fin.last N).castSucc.succAbove k.castSucc = k.castSucc.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (by simp)

private theorem p_succAbove_last (N : ℕ) :
    (Fin.last N).castSucc.succAbove (Fin.last N) = Fin.last (N+1) :=
  Fin.succAbove_of_le_castSucc _ _ le_rfl

private theorem eq_finSum_first (N : ℕ) :
    (@finSumFinEquiv N 2).symm (Fin.last N).castSucc = Sum.inr 0 := by
  rw [show (Fin.last N).castSucc = Fin.natAdd N (0 : Fin 2) by exact Fin.ext rfl]
  exact finSumFinEquiv_symm_apply_natAdd 0

private theorem eq_finSum_last (N : ℕ) :
    (@finSumFinEquiv N 2).symm (Fin.last (N+1)) = Sum.inr 1 := by
  rw [show Fin.last (N+1) = Fin.natAdd N (1 : Fin 2) by exact Fin.ext rfl]
  exact finSumFinEquiv_symm_apply_natAdd 1

private theorem eq_finSum_cast (N : ℕ) (k : Fin N) :
    (@finSumFinEquiv N 2).symm k.castSucc.castSucc = Sum.inl k := by
  rw [show k.castSucc.castSucc = Fin.castAdd 2 k by exact Fin.ext rfl]
  exact finSumFinEquiv_symm_apply_castAdd k

@[simp] private theorem finTwo_cases_one {α : Type*} (a : α) (f : Fin 1 → α) :
    Fin.cases (motive := fun _ => α) a f (1 : Fin 2) = f 0 := rfl

@[simp] private theorem fixedFirst_apply_last_succ (n : ℕ) :
    fixedFirst (n+1) (Fin.last (n+1)) = Sum.inl (Fin.last n) := by
  rw [show Fin.last (n+1) = (Fin.last n).succ by exact Fin.ext rfl]
  exact fixedFirst_apply_succ _ _

theorem move_sortedCrossJet (N : ℕ) (f : ℝ → ℝ) (a x y : ℝ) :
    let A := sortedCrossJet N f a x y
    Matrix.of (Fin.insertNth (α := fun _ => Fin (N+2) → ℝ)
      (Fin.last N).castSucc (A 0) (fun i => A i.succ)) =
      (schurCrossJet N f a x y).submatrix (@finSumFinEquiv N 2).symm finSumFinEquiv.symm := by
  dsimp only
  let A := sortedCrossJet N f a x y
  let p := (Fin.last N).castSucc
  have hp := Fin.insertNth_apply_same (α := fun _ => Fin (N+2) → ℝ) p (A 0) (fun i => A i.succ)
  have hk (i : Fin (N+1)) := Fin.insertNth_apply_succAbove
    (α := fun _ => Fin (N+2) → ℝ) p (A 0) (fun i => A i.succ) i
  ext i j
  refine p.succAboveCases ?_ (fun k => ?_) i
  · rw [Matrix.of_apply, congrFun hp j]
    refine Fin.lastCases ?_ (fun j₁ => ?_) j
    · simp [A, p, sortedCrossJet, schurCrossJet, borderedJets, eq_finSum_first, eq_finSum_last, crossW]
    · refine Fin.lastCases ?_ (fun j₀ => ?_) j₁ <;>
        simp [A, p, sortedCrossJet, schurCrossJet, borderedJets, eq_finSum_first, eq_finSum_cast, crossV, crossW]
  · rw [Matrix.of_apply, congrFun (hk k) j]
    refine Fin.lastCases ?_ (fun k₀ => ?_) k
    · simp only [p, p_succAbove_last]
      refine Fin.lastCases ?_ (fun j₁ => ?_) j
      · simp [A, sortedCrossJet, schurCrossJet, borderedJets, eq_finSum_last, crossW]
      · refine Fin.lastCases ?_ (fun j₀ => ?_) j₁ <;>
          simp [A, sortedCrossJet, schurCrossJet, borderedJets, eq_finSum_first, eq_finSum_last,
            eq_finSum_cast, crossV, crossW]
    · simp only [p, p_succAbove_cast]
      refine Fin.lastCases ?_ (fun j₁ => ?_) j
      · simp [A, sortedCrossJet, schurCrossJet, borderedJets, eq_finSum_cast, eq_finSum_last, crossU]
      · refine Fin.lastCases ?_ (fun j₀ => ?_) j₁ <;>
          simp [A, sortedCrossJet, schurCrossJet, borderedJets, eq_finSum_first, eq_finSum_cast,
            crossU, hankelJetNext, hankelJet]

theorem signed_schurCrossJet {f : ℝ → ℝ} (N : ℕ) {a x y s : ℝ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (ha : 0 < a) (hx : x < 0) (hax : -a/2 < x)
    (hy : 0 < y) (hs : weakSampleSign f s (N+2)) :
    0 ≤ ((-1 : ℝ)^N * s) * (schurCrossJet N f a x y).det := by
  have hh := signed_det_moveFirstRow (Fin.last N).castSucc (sortedCrossJet N f a x y) s
    (signed_cross_border_nonneg (N+1) hf ha hx hax hy hs)
  rw [move_sortedCrossJet, Matrix.det_submatrix_equiv_self] at hh
  exact hh

#print axioms signed_schurCrossJet

end Nuttall.LimitTwo
