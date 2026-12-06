import Nuttall.LimitTwoCrossIdentification

/-! Match all components of the cross identity with the actual Hankel jets. -/
namespace Nuttall.LimitTwo

open Set Matrix

noncomputable def crossPointMinor (N : ℕ) (f : ℝ → ℝ) (a x y : ℝ) : ℝ :=
  (mixedSingleBorder (hankelJet N f a) (crossU N f a y)
    (crossV N f a x) (crossW N f a x y) 0 1).det

private theorem left_singleBorder_eq (N : ℕ) (f : ℝ → ℝ) (a x y : ℝ) :
    mixedSingleBorder (hankelJet N f a) (crossU N f a y)
      (crossV N f a x) (crossW N f a x y) 0 0 =
      monicJetBorder (hankelJet N f a) (hankelJetNext N f a) f (a+x) := by
  ext (i | i) (j | j) <;> simp [mixedSingleBorder, monicJetBorder, crossU, crossV, crossW]

private theorem right_singleBorder_eq (N : ℕ) (f : ℝ → ℝ) (a x y : ℝ) :
    mixedSingleBorder (hankelJet N f a) (crossU N f a y)
      (crossV N f a x) (crossW N f a x y) 1 1 =
      (monicJetBorder (hankelJet N f a) (hankelJetNext N f a) f (a+y)).transpose := by
  ext (i | i) (j | j) <;> simp [mixedSingleBorder, monicJetBorder, crossU, crossV, crossW,
    hankelJet, hankelJetNext, Nat.add_comm]

private theorem central_singleBorder_eq (N : ℕ) (f : ℝ → ℝ) (a x y : ℝ) :
    (mixedSingleBorder (hankelJet N f a) (crossU N f a y)
      (crossV N f a x) (crossW N f a x y) 1 0).submatrix (fixedLast N) (fixedLast N) =
      hankelJet (N+1) f a := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;>
    refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [mixedSingleBorder, crossU, crossV, crossW, hankelJet, hankelJetNext]

theorem hankel_cross_det_identity (N : ℕ) (f : ℝ → ℝ) (a x y : ℝ)
    (hA : (hankelJet N f a).det ≠ 0) :
    (hankelJet N f a).det * (schurCrossJet N f a x y).det =
      (monicJetBorder (hankelJet N f a) (hankelJetNext N f a) f (a+x)).det *
      (monicJetBorder (hankelJet N f a) (hankelJetNext N f a) f (a+y)).det -
      crossPointMinor N f a x y * (hankelJet (N+1) f a).det := by
  have hh := mixedBorder_det_identity (hankelJet N f a) (crossU N f a y)
    (crossV N f a x) (crossW N f a x y) hA
  have he := congrArg Matrix.det (central_singleBorder_eq N f a x y)
  rw [Matrix.det_submatrix_equiv_self] at he
  rw [left_singleBorder_eq, right_singleBorder_eq, Matrix.det_transpose, he] at hh
  exact hh

#print axioms hankel_cross_det_identity

end Nuttall.LimitTwo
