import Nuttall.MatrixRowMargin
import Mathlib.LinearAlgebra.Matrix.Block

namespace Nuttall

open scoped BigOperators

/-- An entrywise moment error E is amplified by at most U² in a
congruence whose basis has absolute row sums bounded by U. -/
theorem abs_pointCongruence_error_le {ι : Type*} [Fintype ι]
    (C A B : Matrix ι ι ℝ) {U E : ℝ} (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hrow : ∀ i, (∑ j, |C i j|) ≤ U)
    (herr : ∀ i j, |A i j-B i j| ≤ E) (i j : ι) :
    |(C*A*C.transpose) i j - (C*B*C.transpose) i j| ≤ E*U^2 := by
  let D := A-B
  have hleft (k l : ι) : |(C*D) k l| ≤ U*E := by
    rw [Matrix.mul_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ a, |C k a| *E := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (herr a l) (abs_nonneg _)
      _ = (∑ a, |C k a|)*E := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow k) hE
  have hdiff : C*A*C.transpose-C*B*C.transpose = C*D*C.transpose := by
    simp [D,mul_sub,sub_mul]
  rw [← Matrix.sub_apply,hdiff,Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a, (U*E)*|C j a| := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, Matrix.transpose_apply]
      exact mul_le_mul_of_nonneg_right (hleft i a) (abs_nonneg _)
    _ = (U*E)*(∑ a, |C j a|) := by rw [Finset.mul_sum]
    _ ≤ (U*E)*U := mul_le_mul_of_nonneg_left (hrow j) (mul_nonneg hU hE)
    _ = _ := by ring

/-- The lower-triangular structure leaves just one diagonal contribution.
The remaining terms need only the lower-triangle residual of C*B. -/
theorem abs_pointCongruence_center_residual_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C B : Matrix ι ι ℝ) (hC : C.IsLowerTriangular) (hB : B.transpose = B)
    {U R : ℝ} (hR : 0 ≤ R) (hrow : ∀ i, (∑ j, |C i j|) ≤ U)
    (hF : ∀ i j, j < i → |(C*B) i j| ≤ R) (i j : ι) :
    |(C*B*C.transpose) i j - Matrix.diagonal (fun k => (C*B) k k * C k k) i j| ≤ U*R := by
  let F := C*B
  let A := F*C.transpose
  let d k := F k k*C k k
  have H (i j : ι) (hji : j ≤ i) :
      |A i j - Matrix.diagonal d i j| ≤ U*R := by
    have hsplit : A i j =
        (∑ k ∈ Finset.univ.erase i, F i k*C j k)+F i i*C j i := by
      unfold A
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    have hsingle : F i i*C j i = Matrix.diagonal d i j := by
      by_cases h : i = j
      · subst j
        simp [d]
      · have hj : j < i := lt_of_le_of_ne hji (fun e => h e.symm)
        rw [hC hj, mul_zero, Matrix.diagonal_apply_ne _ h]
    rw [hsplit,hsingle,add_sub_cancel_right]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k ∈ Finset.univ.erase i, |C j k| *R := by
        apply Finset.sum_le_sum
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        by_cases hlt : k < i
        · rw [abs_mul, mul_comm |F i k|]
          exact mul_le_mul_of_nonneg_left (hF i k hlt) (abs_nonneg _)
        · have hik : i < k := lt_of_le_of_ne (le_of_not_gt hlt) (fun e => hki e.symm)
          simp [hC (hji.trans_lt hik)]
      _ = (∑ k ∈ Finset.univ.erase i, |C j k|)*R := by rw [Finset.sum_mul]
      _ ≤ (∑ k, |C j k|)*R := mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => abs_nonneg _)) hR
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow j) hR
  change |A i j - Matrix.diagonal d i j| ≤ U*R
  rcases le_total j i with h | h
  · exact H i j h
  · have hs : A.transpose = A := by
      unfold A F
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB, mul_assoc]
    have hx : A i j = A j i := by
      calc
        A i j = A.transpose i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hs.symm
        _ = A j i := rfl
    have hd : Matrix.diagonal d i j = Matrix.diagonal d j i := by
      by_cases h' : i = j
      · subst j; rfl
      · simp [h',show j ≠ i from fun e => h' e.symm]
    rw [hx,hd]
    exact H j i h

/-- This is the certified residual radius U*R + E*U² from the point
witness files, before checking the dimension times the radius. -/
theorem abs_pointCongruence_total_residual_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C A B : Matrix ι ι ℝ) (hC : C.IsLowerTriangular) (hB : B.transpose = B)
    {U R E : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hrow : ∀ i, (∑ j, |C i j|) ≤ U) (hF : ∀ i j, j < i → |(C*B) i j| ≤ R)
    (herr : ∀ i j, |A i j-B i j| ≤ E) (i j : ι) :
    |(C*A*C.transpose) i j - Matrix.diagonal (fun k => (C*B) k k * C k k) i j| ≤ U*R+E*U^2 := by
  let x := (C*A*C.transpose) i j
  let y := (C*B*C.transpose) i j
  let z := Matrix.diagonal (fun k => (C*B) k k*C k k) i j
  change |x-z| ≤ _
  rw [show x-z = (y-z)+(x-y) by ring]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_pointCongruence_center_residual_le C B hC hB hR hrow hF i j)
      (abs_pointCongruence_error_le C A B hU hE hrow herr i j))

/-- Real soundness of the point-witness residual test. Scale, positivity
or negativity of the target sign, and moment enclosures are supplied
separately by the replay. -/
theorem pointCongruence_det_sign_of_residual {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C A B : Matrix ι ι ℝ) (hC : C.IsLowerTriangular) (hB : B.transpose = B)
    (hdiag : ∀ i, C i i ≠ 0)
    {U R E : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hrow : ∀ i, (∑ j, |C i j|) ≤ U) (hF : ∀ i j, j < i → |(C*B) i j| ≤ R)
    (herr : ∀ i j, |A i j-B i j| ≤ E)
    (hmargin : ∀ i, (Fintype.card ι:ℝ)*(U*R+E*U^2) < |(C*B) i i*C i i|) :
    0 < (∏ i, (C*B) i i*C i i)*A.det := by
  let d i := (C*B) i i*C i i
  have hm (i : ι) :
      (∑ j, |(C*A*C.transpose) i j - Matrix.diagonal d i j|) < |d i| := by
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun j _ =>
      abs_pointCongruence_total_residual_le C A B hC hB hU hR hE hrow hF herr i j)) ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact hmargin i
  have h := det_sign_matches_diagonal_of_row_margin _ d hm
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at h
  have hCdet : C.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular C hC]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)
  apply (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hCdet)).mp
  convert h using 1
  ring

#print axioms pointCongruence_det_sign_of_residual
#print axioms abs_pointCongruence_total_residual_le
#print axioms abs_pointCongruence_error_le

end Nuttall
