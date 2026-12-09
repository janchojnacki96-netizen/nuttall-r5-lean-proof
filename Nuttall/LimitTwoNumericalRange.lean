import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The numerical-range step for (9.1), using the Euclidean operator
norm and not assuming a normal Jacobi matrix. -/
namespace Nuttall.LimitTwo
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem imaginary_coercivity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : ℂ) (H B : E →L[ℂ] E) (R : ℝ) (hR : ‖B‖ ≤ R)
    (hH : ∀ v, (inner ℂ v (H v)).im=0) (v : E) :
    (|z.im|-R)*‖v‖ ≤ ‖z • v-H v-Complex.I • B v‖ := by
  by_cases hv : v=0
  · simp [hv]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let P : ℂ := inner ℂ v (B v)
  let Q : ℂ := inner ℂ v (z • v-H v-Complex.I • B v)
  have E : Q.im = z.im*‖v‖^2-P.re := by
    unfold Q P
    rw [inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [pow_two,Complex.mul_im,Complex.mul_re,Complex.sub_im,hH]
  have hQ : |Q.im| ≤ ‖v‖*‖z • v-H v-Complex.I • B v‖ :=
    (Complex.abs_im_le_norm Q).trans (norm_inner_le_norm _ _)
  have hP : |P.re| ≤ R*‖v‖^2 := calc
    _ ≤ ‖P‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖*‖B v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖*(‖B‖*‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm v) (norm_nonneg _)
    _ ≤ ‖v‖*(R*‖v‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
      (norm_nonneg _)
    _ = _ := by ring
  have h : |z.im| *‖v‖^2 ≤ |Q.im|+|P.re| := calc
    _ = |z.im*‖v‖^2| := by rw [abs_mul,abs_of_nonneg (sq_nonneg ‖v‖)]
    _ = |Q.im+P.re| := by rw [E]; ring_nf
    _ ≤ _ := abs_add_le _ _
  apply (mul_le_mul_iff_right₀ hv').mp
  nlinarith only [h,hP,hQ]

/-- Outside the imaginary strip of width ‖B‖, the Hermitian-real-part
matrix H+iB has no eigenvalue, and the actual Euclidean matrix inverse
satisfies the numerical-range resolvent estimate. H+iB need not be normal. -/
theorem matrix_resolvent_le_of_hermitian_realPart {n : Type*} [Fintype n] [DecidableEq n]
    (H B : Matrix n n ℂ) (hH : H.IsHermitian) {R : ℝ} (hB : ‖B‖ ≤ R)
    {z : ℂ} (hz : R < |z.im|) :
    let A : Matrix n n ℂ := z • 1-H-Complex.I • B
    IsUnit A.det ∧ ‖A⁻¹‖ ≤ 1/(|z.im|-R) := by
  intro A
  let e := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  let d := |z.im|-R
  have hd : 0 < d := sub_pos.mpr hz
  have hM (v : EuclideanSpace ℂ n) :
      (inner ℂ v (e H v)).im=0 := by
    change (inner ℂ v ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H) v)).im=0
    rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
    rw [dotProduct_comm]
    exact hH.im_star_dotProduct_mulVec_self _
  have hC (v : EuclideanSpace ℂ n) : d*‖v‖ ≤ ‖e A v‖ := by
    have E : e A v = z • v-e H v-Complex.I • e B v := by
      unfold A e
      simp only [map_sub, map_smul, map_one, _root_.sub_apply,
        _root_.smul_apply,one_apply_eq_self]
    rw [E]
    exact imaginary_coercivity z (e H) (e B) R hB hM v
  have hI : Function.Injective (fun x : n → ℂ => A *ᵥ x) := by
    intro x y h
    change A *ᵥ x = A *ᵥ y at h
    have E : e A (WithLp.toLp 2 (x-y)) = 0 := by
      change WithLp.toLp 2 (A *ᵥ (x-y))=0
      rw [Matrix.mulVec_sub,h,sub_self]
      rfl
    have K := hC (WithLp.toLp 2 (x-y))
    rw [E,norm_zero] at K
    have J : ‖WithLp.toLp 2 (x-y)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right K hd) (norm_nonneg _)
    have G : x-y=0 := WithLp.toLp_injective 2 (norm_eq_zero.mp J)
    exact sub_eq_zero.mp G
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hI)
  refine ⟨hdet,?_⟩
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have E : e A (e A⁻¹ v)=v := by
    change (e A * e A⁻¹) v = v
    rw [← map_mul,Matrix.mul_nonsing_inv _ hdet,map_one,one_apply_eq_self]
  have K := hC (e A⁻¹ v)
  rw [E] at K
  have G : ‖e A⁻¹ v‖ ≤ ‖v‖/d := (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact K)
  change ‖e A⁻¹ v‖ ≤ (1/d)*‖v‖
  convert G using 1
  ring

/-- The finite Schur test for the Euclidean operator norm: the same
nonnegative row and column cap suffices, with that constant exactly. -/
theorem matrix_l2_opNorm_le_of_row_and_column_sums {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ i, ∑ j, ‖B i j‖ ≤ R) (hc : ∀ j, ∑ i, ‖B i j‖ ≤ R) :
    ‖B‖ ≤ R := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun v => ?_
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp
  change ‖T v‖^2 ≤ (R*‖v‖)^2
  have hRow (i : n) :
      ‖WithLp.ofLp (T v) i‖^2 ≤ R*(∑ j, ‖B i j‖*‖WithLp.ofLp v j‖^2) := by
    let f (j : n) := ‖B i j‖
    let g (j : n) := ‖WithLp.ofLp v j‖
    have h0 : ‖WithLp.ofLp (T v) i‖ ≤ ∑ j, f j*g j := by
      simp only [T,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct]
      simpa [f,g,norm_mul] using norm_sum_le (Finset.univ : Finset n)
        (fun j => B i j * WithLp.ofLp v j)
    have h1 : (∑ j, f j*g j)^2 ≤ (∑ j, f j)*(∑ j, f j*(g j)^2) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun _ _ => by positivity) (fun _ _ => by positivity)
      intro j _
      exact (by ring : (f j*g j)^2=f j*(f j*(g j)^2)).le
    exact ((pow_le_pow_left₀ (norm_nonneg _) h0 2).trans h1).trans
      (mul_le_mul_of_nonneg_right (hr i) (Finset.sum_nonneg fun _ _ => by positivity))
  calc
    _ = ∑ i, ‖WithLp.ofLp (T v) i‖^2 := EuclideanSpace.norm_sq_eq _
    _ ≤ ∑ i, R*(∑ j, ‖B i j‖*‖WithLp.ofLp v j‖^2) := Finset.sum_le_sum fun i _ => hRow i
    _ = R*(∑ j, (∑ i, ‖B i j‖)*‖WithLp.ofLp v j‖^2) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ R*(∑ j, R*‖WithLp.ofLp v j‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hR
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
    _ = (R*‖v‖)^2 := by rw [← Finset.mul_sum,← EuclideanSpace.norm_sq_eq,mul_pow]; ring

/-- Each matrix entry is dominated by the actual Euclidean operator
norm, using the corresponding coordinate unit vector. -/
theorem matrix_entry_norm_le_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ n := PiLp.single 2 j 1
  have hV : ‖v‖=1 := by simp [v,PiLp.norm_single]
  have hM : (WithLp.ofLp ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) v)) i = A i j := by
    rw [Matrix.ofLp_toEuclideanCLM]
    change (A *ᵥ Pi.single j 1) i = A i j
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← hM,Matrix.cstar_norm_def]
  exact (PiLp.norm_apply_le _ _).trans (by
    simpa only [hV,mul_one] using
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm v))

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.matrix_resolvent_le_of_hermitian_realPart

#print axioms Nuttall.LimitTwo.matrix_l2_opNorm_le_of_row_and_column_sums

#print axioms Nuttall.LimitTwo.matrix_entry_norm_le_l2_opNorm
