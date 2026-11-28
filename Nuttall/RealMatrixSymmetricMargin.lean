import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Instances.Matrix

namespace Nuttall

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-- The real symmetric part used in the parity-layer estimate. -/
noncomputable def realMatrixSymmetricPart {ι : Type*} (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1/2:ℝ) • (A + A.transpose)

theorem realMatrixSymmetricPart_add {ι : Type*} (A B : Matrix ι ι ℝ) :
    realMatrixSymmetricPart (A+B) = realMatrixSymmetricPart A+realMatrixSymmetricPart B := by
  ext i j
  simp only [realMatrixSymmetricPart, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

theorem realMatrixSymmetricPart_sub {ι : Type*} (A B : Matrix ι ι ℝ) :
    realMatrixSymmetricPart (A-B) = realMatrixSymmetricPart A-realMatrixSymmetricPart B := by
  ext i j
  simp only [realMatrixSymmetricPart, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

theorem realMatrixSymmetricPart_smul {ι : Type*} (c : ℝ) (A : Matrix ι ι ℝ) :
    realMatrixSymmetricPart (c • A) = c • realMatrixSymmetricPart A := by
  ext i j
  simp only [realMatrixSymmetricPart, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

theorem norm_realMatrixSymmetricPart_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ‖realMatrixSymmetricPart A‖ ≤ ‖A‖ := by
  have ht : ‖A.transpose‖ = ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  rw [realMatrixSymmetricPart, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := norm_add_le A A.transpose
  rw [ht] at h
  linarith

theorem dotProduct_mulVec_realMatrixSymmetricPart {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (realMatrixSymmetricPart A *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  rw [realMatrixSymmetricPart, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec]
  ring

private theorem det_pos_of_real_quadratic_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) : 0 < A.det := by
  let f (t : ℝ) := ((1-t) • (1 : Matrix ι ι ℝ) + t • A).det
  have hf : Continuous f := by
    apply Continuous.matrix_det
    fun_prop
  have hzero : f 0 = 1 := by simp [f]
  have hone : f 1 = A.det := by simp [f]
  have hno (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : f t ≠ 0 := by
    intro hz
    have hz' : ((1-t) • (1 : Matrix ι ι ℝ) + t • A).det = 0 := hz
    obtain ⟨x, hx, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz'
    have hquad : 0 < (1-t)*(x ⬝ᵥ x) + t*(x ⬝ᵥ (A *ᵥ x)) := by
      have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
        (Ne.symm (fun hz => hx (dotProduct_self_eq_zero.mp hz)))
      rcases ht.1.eq_or_lt with h | h
      · simpa [← h] using hxx
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hxx.le)
          (mul_pos h (hA x hx))
    have hn := congrArg (x ⬝ᵥ ·) hker
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hn
    exact hquad.ne' hn
  by_contra! hdet
  have hm : (0:ℝ) ∈ Set.Icc (f 1) (f 0) := by simp [hzero, hone, hdet]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hf.continuousOn hm
  exact hno t ht he

/-- Controlling the symmetric part alone suffices for the determinant sign.
The skew-symmetric part drops out of the real quadratic form. -/
theorem det_pos_of_realMatrixSymmetricPart_margin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ‖realMatrixSymmetricPart A - 1‖ < 1) : 0 < A.det := by
  apply det_pos_of_real_quadratic_pos
  intro x hx
  let B := realMatrixSymmetricPart A - 1
  let v := (EuclideanSpace.equiv ι ℝ).symm x
  let w := (EuclideanSpace.equiv ι ℝ).symm (B *ᵥ x)
  have hpos : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro hv
    apply hx
    simpa [v] using congrArg (EuclideanSpace.equiv ι ℝ) hv
  have hw : ‖w‖ ≤ ‖B‖*‖v‖ := by
    simpa [w, v] using Matrix.l2_opNorm_mulVec B v
  have hxy : |x ⬝ᵥ (B *ᵥ x)| ≤ ‖v‖ * ‖w‖ := by
    have h := abs_real_inner_le_norm v w
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [v, w, dotProduct_comm] using h
  have hxx : x ⬝ᵥ x = ‖v‖^2 := by
    have h := real_inner_self_eq_norm_sq v
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [v] using h
  have hB : ‖B‖ < 1 := hA
  have hb : |x ⬝ᵥ (B *ᵥ x)| < x ⬝ᵥ x := by
    rw [hxx]
    calc
      _ ≤ ‖v‖*(‖B‖*‖v‖) := hxy.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      _ < ‖v‖*(1*‖v‖) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hB hpos) hpos
      _ = _ := by ring
  have hb' := (abs_lt.mp hb).1
  dsimp only [B] at hb'
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    dotProduct_mulVec_realMatrixSymmetricPart] at hb'
  linarith only [hb']

#print axioms det_pos_of_realMatrixSymmetricPart_margin

end Nuttall
