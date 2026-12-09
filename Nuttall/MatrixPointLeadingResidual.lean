import Nuttall.MatrixPointResidual
import Mathlib.Data.Fin.Embedding

namespace Nuttall

open scoped BigOperators

private theorem abs_sum_leading_row_le {n p : ℕ} (hpn : p ≤ n)
    (C : Matrix (Fin n) (Fin n) ℝ) (i : Fin p) :
    (∑ j : Fin p, |C (Fin.castLE hpn i) (Fin.castLE hpn j)|) ≤
      ∑ j : Fin n, |C (Fin.castLE hpn i) j| := by
  let e := Fin.castLEEmb hpn
  calc
    _ = ∑ j ∈ Finset.univ.map e, |C (Fin.castLE hpn i) j| := by
      rw [Finset.sum_map]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)

private theorem leading_mul_apply {n p : ℕ} (hpn : p ≤ n)
    (C B : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsLowerTriangular) (i j : Fin p) :
    ((C.submatrix (Fin.castLE hpn) (Fin.castLE hpn)) *
      (B.submatrix (Fin.castLE hpn) (Fin.castLE hpn))) i j =
      (C*B) (Fin.castLE hpn i) (Fin.castLE hpn j) := by
  let e := Fin.castLEEmb hpn
  simp only [Matrix.mul_apply,Matrix.submatrix_apply]
  calc
    _ = ∑ k ∈ Finset.univ.map e, C (Fin.castLE hpn i) k * B k (Fin.castLE hpn j) := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hkm
      have hk : p ≤ k.val := by
        by_contra! h
        exact hkm (Finset.mem_map.mpr ⟨⟨k.val,h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hz : C (Fin.castLE hpn i) k = 0 := hC (show Fin.castLE hpn i < k from i.isLt.trans_le hk)
      rw [hz,zero_mul]

/-- Every leading block inherits the integer witness margin for the full
size, since discarded terms of a lower triangular row are zero. -/
theorem pointCongruence_leading_det_sign_of_residual {n p : ℕ} (hpn : p ≤ n)
    (C A B : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.IsLowerTriangular) (hB : B.transpose= B) (hdiag : ∀ i, C i i ≠ 0)
    {U R E : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hrow : ∀ i, (∑ j, |C i j|) ≤ U)
    (hF : ∀ (i j : Fin n), j < i → |(C*B) i j| ≤ R)
    (herr : ∀ i j, |A i j-B i j| ≤ E)
    (hmargin : ∀ i, (n:ℝ)*(U*R+E*U^2) < |(C*B) i i*C i i|) :
    0 < (∏ i : Fin p, (C*B) (Fin.castLE hpn i) (Fin.castLE hpn i) *
      C (Fin.castLE hpn i) (Fin.castLE hpn i)) *
      (A.submatrix (Fin.castLE hpn) (Fin.castLE hpn)).det := by
  let e := Fin.castLE hpn
  let C' := C.submatrix e e
  let B' := B.submatrix e e
  let A' := A.submatrix e e
  have hC' : C'.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    exact hC (show e i < e j from hij)
  have hB' : B'.transpose = B' := by
    ext i j
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M (e i) (e j)) hB
  have hF' (i j : Fin p) (hij : j < i) : |(C'*B') i j| ≤ R := by
    rw [leading_mul_apply hpn C B hC]
    exact hF (e i) (e j) hij
  have hm' (i : Fin p) :
      (Fintype.card (Fin p):ℝ)*(U*R+E*U^2) < |(C'*B') i i*C' i i| := by
    rw [Fintype.card_fin,leading_mul_apply hpn C B hC]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hpn) (by positivity)).trans_lt (hmargin (e i))
  have H := pointCongruence_det_sign_of_residual C' A' B' hC' hB'
    (fun i => hdiag (e i)) hU hR hE
    (fun i => (abs_sum_leading_row_le hpn C i).trans (hrow (e i))) hF'
    (fun i j => herr (e i) (e j)) hm'
  simpa only [C',B',A',e,leading_mul_apply hpn C B hC, Matrix.submatrix_apply] using H

#print axioms pointCongruence_leading_det_sign_of_residual

end Nuttall
