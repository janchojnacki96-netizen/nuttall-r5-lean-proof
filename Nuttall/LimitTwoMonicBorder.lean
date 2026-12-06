import Nuttall.LimitTwoMixedSchur
import Nuttall.LimitTwoPsiAnalytic

/-! The singly bordered determinant as the residual of a monic jet relation. -/
namespace Nuttall.LimitTwo

open Set Matrix

noncomputable def monicJetBorder {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) ℝ :=
  fromBlocks A (Matrix.of fun i _ => u i)
    (Matrix.of fun _ j => iteratedDeriv j.val f t)
    (Matrix.of fun _ _ => iteratedDeriv N f t)

theorem monicJetBorder_det {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → ℝ) (f : ℝ → ℝ) (t : ℝ) (hA : A.det ≠ 0) :
    (monicJetBorder A u f t).det = A.det *
      (iteratedDeriv N f t - ∑ i : Fin N, ((A⁻¹).mulVec u) i * iteratedDeriv i.val f t) := by
  let U : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun i _ => u i
  let V : Matrix (Fin 1) (Fin N) ℝ := Matrix.of fun _ j => iteratedDeriv j.val f t
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => iteratedDeriv N f t
  have hh := criticalJet_schur_quotient A U V W hA
  rw [Matrix.det_fin_one, eq_div_iff hA] at hh
  have hx : (V * A⁻¹ * U) 0 0 =
      ∑ i : Fin N, ((A⁻¹).mulVec u) i * iteratedDeriv i.val f t := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    simp only [U, V, Matrix.of_apply, mul_comm]
  change (fromBlocks A U V W).det = _
  rw [← hh, Matrix.sub_apply, hx]
  exact mul_comm _ _

/-- Two independent nonvanishing choices require no separate analyticity
proof for the determinant itself. -/
theorem exists_nonzero_monicJetBorder {N m : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ)
    (hA : A.det ≠ 0) (hm : N ≤ m) {V : Set ℝ}
    (hV : IsOpen V) (hne : V.Nonempty) (hpos : V ⊆ Ioi 0) :
    ∃ t ∈ V, (monicJetBorder A u (psi m) t).det ≠ 0 := by
  obtain ⟨t, ht, hne⟩ := exists_nonzero_psi_jet_residual hm ((A⁻¹).mulVec u) hV hne hpos
  refine ⟨t, ht, ?_⟩
  rw [monicJetBorder_det A u (psi m) t hA]
  exact mul_ne_zero hA (sub_ne_zero.mpr hne)

#print axioms monicJetBorder_det
#print axioms exists_nonzero_monicJetBorder

end Nuttall.LimitTwo
