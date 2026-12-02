import Nuttall.ShiftCoreNorm

namespace Nuttall

open scoped BigOperators Matrix.Norms.L2Operator

/-- An uncorrected tail sum adds its restricted norm budget to the first
term's error and the scalar downward correction. The first-term bound
can be measured on the full square. -/
theorem norm_restricted_schur_budget
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : ι ↪ κ) (U : Matrix κ κ ℝ)
    (I : Finset ℕ) (A : ℕ → Matrix κ κ ℝ) (w B : ℕ → ℝ)
    {E₀ e₁ : ℝ} (h₀ : ‖U-1‖ ≤ E₀) (h₁ : 0 ≤ e₁)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hA : ∀ i ∈ I, ‖(A i).submatrix f f‖ ≤ B i) :
    ‖(U + (∑ i ∈ I, w i • A i) - e₁ • (1 : Matrix κ κ ℝ)).submatrix f f-1‖ ≤
      E₀+e₁+∑ i ∈ I, w i*B i := by
  let V := (U-1).submatrix f f
  let T (i : ℕ) := w i • (A i).submatrix f f
  let I₁ : Matrix ι ι ℝ := 1
  have he : (U+(∑ i ∈ I, w i • A i)-e₁ • (1 : Matrix κ κ ℝ)).submatrix f f-1 =
      V+(∑ i ∈ I,T i)-e₁ • I₁ := by
    ext i j
    simp only [V,T,I₁,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,f.injective.eq_iff]
    ring
  have hV : ‖V‖ ≤ E₀ := (norm_submatrix_le _ f).trans h₀
  have hT : ‖∑ i ∈ I,T i‖ ≤ ∑ i ∈ I,w i*B i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    change ‖w i • (A i).submatrix f f‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (hA i hi) (hw i hi)
  have hI₁ : ‖I₁‖ ≤ 1 := by
    change ‖Matrix.diagonal (1 : ι → ℝ)‖ ≤ 1
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (by intro i; simp)
  have he₁ : ‖e₁ • I₁‖ ≤ e₁ := by
    rw [norm_smul,Real.norm_of_nonneg h₁]
    exact mul_le_of_le_one_right h₁ hI₁
  rw [he]
  exact ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hV hT)) he₁)).trans_eq (by ring)

#print axioms norm_restricted_schur_budget

end Nuttall
