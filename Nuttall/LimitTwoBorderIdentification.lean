import Nuttall.LimitTwoMixedLimitSigns
import Nuttall.LimitTwoMonicBorder
import Nuttall.LimitTwoRowInsertion

/-! Identify the singly bordered limits with monic Schur borders. -/
namespace Nuttall.LimitTwo

open Set Matrix

noncomputable def hankelJet (N : ℕ) (f : ℝ → ℝ) (a : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => iteratedDeriv (i.val+j.val) f a

noncomputable def hankelJetNext (N : ℕ) (f : ℝ → ℝ) (a : ℝ) : Fin N → ℝ :=
  fun i => iteratedDeriv (i.val+N) f a

private theorem rightBorder_eq_monic_reindexed (N : ℕ) (f : ℝ → ℝ) (a y : ℝ) :
    (borderedJets f a (fun _ => y) Fin.elim0).submatrix (fixedLast N) (movingOnly (N+1)) =
      (monicJetBorder (hankelJet N f a) (hankelJetNext N f a) f (a+y)).submatrix
        (fixedLast N) (fixedLast N) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;>
    refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [borderedJets, monicJetBorder, hankelJet, hankelJetNext]

private theorem leftBorder_move_eq_right (N : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    let A := (borderedJets f a (fun _ => x) Fin.elim0).submatrix (fixedFirst N) (movingOnly (N+1))
    Matrix.of (Fin.insertNth (α := fun _ => Fin (N+1) → ℝ)
      (Fin.last N) (A 0) (fun i => A i.succ)) =
      (borderedJets f a (fun _ => x) Fin.elim0).submatrix (fixedLast N) (movingOnly (N+1)) := by
  dsimp only
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [Matrix.of_apply]
    have he := Fin.insertNth_apply_same (α := fun _ => Fin (N+1) → ℝ)
      (Fin.last N) (((borderedJets f a (fun _ => x) Fin.elim0).submatrix
        (fixedFirst N) (movingOnly (N+1))) 0)
      (fun i => ((borderedJets f a (fun _ => x) Fin.elim0).submatrix
        (fixedFirst N) (movingOnly (N+1))) i.succ)
    rw [congrFun he j]
    simp
  · rw [Matrix.of_apply, ← Fin.succAbove_last_apply]
    have he := Fin.insertNth_apply_succAbove (α := fun _ => Fin (N+1) → ℝ)
      (Fin.last N) (((borderedJets f a (fun _ => x) Fin.elim0).submatrix
        (fixedFirst N) (movingOnly (N+1))) 0)
      (fun i => ((borderedJets f a (fun _ => x) Fin.elim0).submatrix
        (fixedFirst N) (movingOnly (N+1))) i.succ) k
    rw [congrFun he j]
    simp

theorem signed_monicJetBorder_right {f : ℝ → ℝ} (N : ℕ) {a y s : ℝ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (ha : 0 < a) (hy : 0 < y)
    (hs : weakSampleSign f s (N+1)) :
    0 ≤ s * (monicJetBorder (hankelJet N f a) (hankelJetNext N f a) f (a+y)).det := by
  simpa only [rightBorder_eq_monic_reindexed, Matrix.det_submatrix_equiv_self] using
    signed_right_border_nonneg N hf ha hy hs

theorem signed_monicJetBorder_left {f : ℝ → ℝ} (N : ℕ) {a x s : ℝ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (ha : 0 < a) (hx : x < 0) (hax : -a/2 < x)
    (hs : weakSampleSign f s (N+1)) :
    0 ≤ ((-1 : ℝ)^N * s) *
      (monicJetBorder (hankelJet N f a) (hankelJetNext N f a) f (a+x)).det := by
  have hh := signed_det_moveFirstRow (Fin.last N) _ s
    (signed_left_border_nonneg N hf ha hx hax hs)
  rw [leftBorder_move_eq_right, rightBorder_eq_monic_reindexed,
    Matrix.det_submatrix_equiv_self] at hh
  exact hh

#print axioms signed_monicJetBorder_right
#print axioms signed_monicJetBorder_left

end Nuttall.LimitTwo
