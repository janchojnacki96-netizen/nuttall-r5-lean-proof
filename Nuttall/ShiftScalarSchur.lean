import Nuttall.MatrixQuadraticMargin
import Nuttall.RealMatrixSymmetricMargin
import Mathlib.LinearAlgebra.Matrix.Block

namespace Nuttall

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

private theorem abs_quadratic_le_norm_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (x : ι → ℝ) : |x ⬝ᵥ (E *ᵥ x)| ≤ ‖E‖*(x ⬝ᵥ x) := by
  let v := (EuclideanSpace.equiv ι ℝ).symm x
  let w := (EuclideanSpace.equiv ι ℝ).symm (E *ᵥ x)
  have hw : ‖w‖ ≤ ‖E‖*‖v‖ := by
    simpa [w, v] using Matrix.l2_opNorm_mulVec E v
  have hxw : |x ⬝ᵥ (E *ᵥ x)| ≤ ‖v‖*‖w‖ := by
    have h := abs_real_inner_le_norm v w
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [v, w, dotProduct_comm] using h
  have hxx : x ⬝ᵥ x = ‖v‖^2 := by
    have h := real_inner_self_eq_norm_sq v
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [v] using h
  calc
    _ ≤ ‖v‖*(‖E‖*‖v‖) := hxw.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    _ = _ := by rw [hxx]; ring

private theorem quadraticLower_of_norm_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {δ : ℝ} (hB : ‖B-1‖ ≤ 1-δ) (x : ι → ℝ) :
    δ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hl := (abs_le.mp ((abs_quadratic_le_norm_mul_self (B-1) x).trans
    (mul_le_mul_of_nonneg_right hB hxx))).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec] at hl
  linarith only [hl]

/-- An operator norm bound on the discarded symmetric correction gives
the lower quadratic comparison obtained by subtracting `e₁ I`. -/
theorem quadraticLower_sub_one_of_symmetricPart_error_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {e₁ : ℝ} (hE : ‖realMatrixSymmetricPart A-B‖ ≤ e₁) (x : ι → ℝ) :
    x ⬝ᵥ ((B-e₁ • (1 : Matrix ι ι ℝ)) *ᵥ x) ≤ x ⬝ᵥ (realMatrixSymmetricPart A *ᵥ x) := by
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hl := (abs_le.mp ((abs_quadratic_le_norm_mul_self (realMatrixSymmetricPart A-B) x).trans
    (mul_le_mul_of_nonneg_right hE hxx))).1
  rw [Matrix.sub_mulVec, dotProduct_sub] at hl
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  linarith only [hl]

/-- The scalar Schur test uses a quadratic lower bound for the complementary
block and a squared Euclidean bound for the coupling column. -/
theorem scalarSchur_quadratic_pos {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} {b : ι → ℝ}
    {a δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hB : ∀ x : ι → ℝ, δ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) (hb : b ⬝ᵥ b ≤ C^2)
    (ha : C^2/δ < a) (x : ι → ℝ) (y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < x ⬝ᵥ (B *ᵥ x) + 2*y*(x ⬝ᵥ b) + a*y^2 := by
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := hxy.resolve_right (fun h => h rfl)
    have hxp : 0 < x ⬝ᵥ x := lt_of_le_of_ne hxx (Ne.symm (fun h => hx (dotProduct_self_eq_zero.mp h)))
    simpa using (mul_pos hδ hxp).trans_le (hB x)
  let s := Real.sqrt (x ⬝ᵥ x)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = x ⬝ᵥ x := Real.sq_sqrt hxx
  have hxb : |x ⬝ᵥ b| ≤ s*C := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hs hC)).mp
    rw [sq_abs, mul_pow, hs2]
    apply le_trans ?_ (mul_le_mul_of_nonneg_left hb hxx)
    simpa only [dotProduct, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x b
  have hcross : -(s*C*|y|) ≤ y*(x ⬝ᵥ b) := by
    have h := neg_abs_le (y*(x ⬝ᵥ b))
    rw [abs_mul, mul_comm (|y|)] at h
    exact (neg_le_neg (mul_le_mul_of_nonneg_right hxb (abs_nonneg y))).trans h
  have hcomplete : δ*s^2 - 2*s*C*|y| + a*y^2 =
      (δ*s-C*|y|)^2/δ+(a-C^2/δ)*y^2 := by
    have h := congrArg (fun t : ℝ => C^2*t) (sq_abs y)
    field_simp [hδ.ne']
    nlinarith only [h]
  have hpos : 0 < (δ*s-C*|y|)^2/δ+(a-C^2/δ)*y^2 :=
    add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hδ.le)
      (mul_pos (sub_pos.mpr ha) (sq_pos_of_ne_zero hy))
  rw [← hcomplete, hs2] at hpos
  linarith only [hpos, hB x, hcross]

private theorem scalarSchur_block_pos {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} {b : ι → ℝ}
    {a δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hB : ∀ x : ι → ℝ, δ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) (hb : b ⬝ᵥ b ≤ C^2)
    (ha : C^2/δ < a) (z : ι ⊕ Unit → ℝ) (hz : z ≠ 0) :
    0 < z ⬝ᵥ (Matrix.fromBlocks B (Matrix.of (fun i _ => b i))
      (Matrix.of (fun _ j => b j)) (Matrix.of (fun _ _ => a)) *ᵥ z) := by
  let x : ι → ℝ := z ∘ Sum.inl
  let y : ℝ := z (Sum.inr ())
  have hz' : z = Sum.elim x (fun _ => y) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => cases i; rfl
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hz
    rw [hz', h.1, h.2]
    funext i
    cases i <;> rfl
  let M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
    Matrix.fromBlocks B (Matrix.of (fun i _ => b i))
      (Matrix.of (fun _ j => b j)) (Matrix.of (fun _ _ => a))
  have hform : z ⬝ᵥ (M *ᵥ z) =
      x ⬝ᵥ (B *ᵥ x) + 2*y*(x ⬝ᵥ b) + a*y^2 := by
    dsimp only [M]
    rw [hz', Matrix.dotProduct_mulVec, Matrix.vecMul_fromBlocks,
      sumElim_dotProduct_sumElim, add_dotProduct, add_dotProduct, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.vecMul, Matrix.of_apply, dotProduct, Finset.univ_unique, Finset.sum_singleton,
      Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
    have hsum : (∑ i, y*b i*x i) = y*(∑ i, x i*b i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsum]
    ring
  change 0 < z ⬝ᵥ (M *ᵥ z)
  rw [hform]
  exact scalarSchur_quadratic_pos hδ hC hB hb ha x y hxy

/-- A block with scalar lower right entry needs only the numerical Schur
inequality to give a positive determinant of the original matrix. -/
theorem det_pos_of_symmetricPart_scalarSchur {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} {B : Matrix ι ι ℝ} {b : ι → ℝ}
    {a δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hS : ∀ z : ι ⊕ Unit → ℝ,
      z ⬝ᵥ (Matrix.fromBlocks B (Matrix.of (fun i _ => b i))
        (Matrix.of (fun _ j => b j)) (Matrix.of (fun _ _ => a)) *ᵥ z) ≤
        z ⬝ᵥ (realMatrixSymmetricPart A *ᵥ z))
    (hB : ∀ x : ι → ℝ, δ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) (hb : b ⬝ᵥ b ≤ C^2)
    (ha : C^2/δ < a) : 0 < A.det := by
  apply det_pos_of_quadratic_margin
  intro z hz
  rw [← dotProduct_mulVec_realMatrixSymmetricPart A z]
  exact (scalarSchur_block_pos hδ hC hB hb ha z hz).trans_le (hS z)

/-- In the central parity block of §4.4 the lower diagonal bound is
`1 - u/N + S - e₁`, and the coupling bound is `F + g₀`. -/
theorem det_pos_of_symmetricPart_preprintSchur {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} {B : Matrix ι ι ℝ} {b : ι → ℝ}
    {a u N S e e₁ P F g₀ : ℝ} (hδ : 0 < 1-e-P) (hC : 0 ≤ F+g₀)
    (hS : ∀ z : ι ⊕ Unit → ℝ,
      z ⬝ᵥ (Matrix.fromBlocks B (Matrix.of (fun i _ => b i))
        (Matrix.of (fun _ j => b j)) (Matrix.of (fun _ _ => a)) *ᵥ z) ≤
        z ⬝ᵥ (realMatrixSymmetricPart A *ᵥ z))
    (hB : ‖B-1‖ ≤ e+P)
    (hb : b ⬝ᵥ b ≤ (F+g₀)^2) (ha : 1-u/N+S-e₁ ≤ a)
    (htest : u/N+e₁-S+(F+g₀)^2/(1-e-P) < 1) : 0 < A.det := by
  have hnorm : ‖B-1‖ ≤ 1-(1-e-P) := by linarith only [hB]
  apply det_pos_of_symmetricPart_scalarSchur hδ hC hS (quadraticLower_of_norm_sub_one_le hnorm) hb
  linarith only [ha, htest]

/-- The positive opposite parity block and the scalar Schur inequality
can be combined under one quadratic lower comparison with the full matrix. -/
theorem det_pos_of_symmetricPart_preprintParitySchur {ι ν : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {A : Matrix (ι ⊕ (ν ⊕ Unit)) (ι ⊕ (ν ⊕ Unit)) ℝ}
    {D : Matrix ι ι ℝ} {B : Matrix ν ν ℝ} {b : ν → ℝ}
    {a u N S e e₁ O P F g₀ : ℝ}
    (hD : ‖D-1‖ ≤ e+O) (hO : e+O < 1) (hδ : 0 < 1-e-P) (hC : 0 ≤ F+g₀)
    (hS : ∀ z : ι ⊕ (ν ⊕ Unit) → ℝ,
      z ⬝ᵥ (Matrix.fromBlocks D 0 0 (Matrix.fromBlocks B (Matrix.of (fun i _ => b i))
        (Matrix.of (fun _ j => b j)) (Matrix.of (fun _ _ => a))) *ᵥ z) ≤
        z ⬝ᵥ (realMatrixSymmetricPart A *ᵥ z))
    (hB : ‖B-1‖ ≤ e+P) (hb : b ⬝ᵥ b ≤ (F+g₀)^2) (ha : 1-u/N+S-e₁ ≤ a)
    (htest : u/N+e₁-S+(F+g₀)^2/(1-e-P) < 1) : 0 < A.det := by
  let M : Matrix (ν ⊕ Unit) (ν ⊕ Unit) ℝ :=
    Matrix.fromBlocks B (Matrix.of (fun i _ => b i))
      (Matrix.of (fun _ j => b j)) (Matrix.of (fun _ _ => a))
  have hdnorm : ‖D-1‖ ≤ 1-(1-e-O) := by linarith only [hD]
  have hbnorm : ‖B-1‖ ≤ 1-(1-e-P) := by linarith only [hB]
  have hCtest : (F+g₀)^2/(1-e-P) < a := by linarith only [ha, htest]
  have hdp : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (D *ᵥ x) := by
    intro x hx
    have hx₀ : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hx₁ : 0 < x ⬝ᵥ x := lt_of_le_of_ne hx₀ (Ne.symm (fun h => hx (dotProduct_self_eq_zero.mp h)))
    exact (mul_pos (by linarith only [hO]) hx₁).trans_le (quadraticLower_of_norm_sub_one_le hdnorm x)
  have hmp : ∀ y : ν ⊕ Unit → ℝ, y ≠ 0 → 0 < y ⬝ᵥ (M *ᵥ y) :=
    scalarSchur_block_pos hδ hC (quadraticLower_of_norm_sub_one_le hbnorm) hb hCtest
  apply det_pos_of_quadratic_margin
  intro z hz
  rw [← dotProduct_mulVec_realMatrixSymmetricPart A z]
  apply lt_of_lt_of_le _ (hS z)
  change 0 < z ⬝ᵥ (Matrix.fromBlocks D 0 0 M *ᵥ z)
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have hz' : z = Sum.elim x y := (Sum.elim_comp_inl_inr z).symm
  rw [hz', Matrix.dotProduct_mulVec, Matrix.vecMul_fromBlocks, sumElim_dotProduct_sumElim]
  simp only [Matrix.vecMul_zero, add_zero, zero_add]
  change 0 < (x ᵥ* D) ⬝ᵥ x + (y ᵥ* M) ⬝ᵥ y
  rw [← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro h
      apply hz
      rw [hz', hx, h]
      funext i
      cases i <;> rfl
    simpa [hx] using hmp y hy
  · have hy : 0 ≤ y ⬝ᵥ (M *ᵥ y) := by
      by_cases h : y = 0
      · simp [h]
      · exact (hmp y h).le
    exact add_pos_of_pos_of_nonneg (hdp x hx) hy

#print axioms det_pos_of_symmetricPart_scalarSchur
#print axioms det_pos_of_symmetricPart_preprintSchur
#print axioms det_pos_of_symmetricPart_preprintParitySchur

end Nuttall
