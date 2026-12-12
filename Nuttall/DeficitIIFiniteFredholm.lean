import Nuttall.DeficitIIPerturbationDeterminant
import Nuttall.DeficitIICauchyBinet
import Nuttall.DeficitIIComplexAndreief
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Nuttall.DeficitII

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {α : Type*} [MeasurableSpace α]
variable {p k : ℕ}

abbrev c4Subsets (p k : ℕ) :=
  (Finset.univ : Finset (Fin p)).powersetCard k

def c4Select (s : c4Subsets p k) :
    Fin k → Fin p :=
  cbIndex s.val
    (Finset.mem_powersetCard.mp s.property).2

def c4Restrict
    (f : Fin p → α → ℂ)
    (s : c4Subsets p k) :
    Fin k → α → ℂ :=
  fun i => f (c4Select s i)

def c4Kernel
    (a b : Fin p → α → ℂ)
    (x y : α) : ℂ :=
  ∑ i, a i x * b i y

def c4KernelMatrix
    (a b : Fin p → α → ℂ)
    (x : Fin k → α) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j =>
    c4Kernel a b (x i) (x j)

/-- Pointwise rectangular Cauchy–Binet
for the actual finite-rank kernel. -/
theorem c4_kernel_det_expand
    (a b : Fin p → α → ℂ)
    (x : Fin k → α) :
    (c4KernelMatrix a b x).det =
      ∑ s ∈ (c4Subsets p k).attach,
        c3EvalDet (c4Restrict b s) x *
        c3EvalDet (c4Restrict a s) x := by
  let U : Matrix (Fin p) (Fin k) ℂ :=
    Matrix.of fun i j => b i (x j)
  let V : Matrix (Fin k) (Fin p) ℂ :=
    Matrix.of fun i j => a j (x i)
  have hK :
      V * U = c4KernelMatrix a b x := by
    ext i j
    simp only [U, V, Matrix.mul_apply,
      Matrix.of_apply, c4KernelMatrix, c4Kernel]
  rw [← hK, cb_det_mul_eq_sum_rectangular_minors]
  apply Finset.sum_congr rfl
  intro s hs
  change
    (U.submatrix (c4Select s) id).det *
      (V.submatrix id (c4Select s)).det =
    c3EvalDet (c4Restrict b s) x *
      c3EvalDet (c4Restrict a s) x
  have hU :
      U.submatrix (c4Select s) id =
        Matrix.of
          (fun i j : Fin k =>
            c4Restrict b s i (x j)) := by
    rfl
  have hV :
      Matrix.transpose
        (V.submatrix id (c4Select s)) =
        Matrix.of
          (fun i j : Fin k =>
            c4Restrict a s i (x j)) := by
    rfl
  rw [hU,
    ← Matrix.det_transpose
      (V.submatrix id (c4Select s)),
    hV]
  rfl

/-- Restricted moment matrices are genuine
principal submatrices after common reindexing. -/
theorem c4_restricted_moment_det
    (μ : Measure α)
    (a b : Fin p → α → ℂ)
    (s : c4Subsets p k) :
    (c3MomentMatrix μ
      (c4Restrict b s)
      (c4Restrict a s)).det =
    principalMinor
      (c3MomentMatrix μ b a) s.val := by
  let e : Fin k ≃ s.val :=
    (Finset.equivFinOfCardEq
      (Finset.mem_powersetCard.mp s.property).2).symm
  let M : Matrix s.val s.val ℂ :=
    (c3MomentMatrix μ b a).submatrix
      Subtype.val Subtype.val
  change (M.submatrix e e).det = M.det
  exact Matrix.det_submatrix_equiv_self e M

section Integration

variable (μ : Measure α) [SigmaFinite μ]

/-- Integrability of the full kernel determinant
at every finite order. -/
theorem c4_integrable_kernel
    (a b : Fin p → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => b i y * a j y) μ)
    (k : ℕ) :
    Integrable
      (fun x : Fin k → α =>
        (c4KernelMatrix a b x).det)
      (Measure.pi (fun _ : Fin k => μ)) := by
  have H :
      Integrable
        (fun x : Fin k → α =>
          ∑ s ∈ (c4Subsets p k).attach,
            c3EvalDet (c4Restrict b s) x *
            c3EvalDet (c4Restrict a s) x)
        (Measure.pi (fun _ : Fin k => μ)) :=
    integrable_finsetSum _
      (fun s _ =>
        c3_integrable_det_product μ
          (c4Restrict b s)
          (c4Restrict a s)
          (fun i j =>
            h (c4Select s i) (c4Select s j)))
  simpa only [← c4_kernel_det_expand] using H

/-- Andréief applied to each actual principal minor,
with no restriction k ≤ p. -/
theorem c4_integral_det_eq_factorial_sum
    (a b : Fin p → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => b i y * a j y) μ)
    (k : ℕ) :
    (∫ x : Fin k → α,
      (c4KernelMatrix a b x).det
      ∂(Measure.pi (fun _ : Fin k => μ))) =
    (k.factorial : ℂ) *
      (∑ s ∈ c4Subsets p k,
        principalMinor
          (c3MomentMatrix μ b a) s) := by
  calc
    _ = ∫ x : Fin k → α,
          (∑ s ∈ (c4Subsets p k).attach,
            c3EvalDet (c4Restrict b s) x *
            c3EvalDet (c4Restrict a s) x)
          ∂(Measure.pi (fun _ : Fin k => μ)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (c4_kernel_det_expand a b)
    _ = ∑ s ∈ (c4Subsets p k).attach,
          ∫ x : Fin k → α,
            c3EvalDet (c4Restrict b s) x *
            c3EvalDet (c4Restrict a s) x
            ∂(Measure.pi (fun _ : Fin k => μ)) :=
      integral_finsetSum _
        (fun s _ =>
          c3_integrable_det_product μ
            (c4Restrict b s)
            (c4Restrict a s)
            (fun i j =>
              h (c4Select s i) (c4Select s j)))
    _ = ∑ s ∈ (c4Subsets p k).attach,
          (k.factorial : ℂ) *
            principalMinor
              (c3MomentMatrix μ b a) s.val := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [c3_andreief μ
        (c4Restrict b s)
        (c4Restrict a s)
        (fun i j =>
          h (c4Select s i) (c4Select s j)),
        c4_restricted_moment_det]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_attach]

def c4Coeff
    (a b : Fin p → α → ℂ)
    (k : ℕ) : ℂ :=
  (∫ x : Fin k → α,
    (c4KernelMatrix a b x).det
    ∂(Measure.pi (fun _ : Fin k => μ))) /
      (k.factorial : ℂ)

/-- Exact Fredholm coefficient at arbitrary order. -/
theorem c4_coeff_eq
    (a b : Fin p → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => b i y * a j y) μ)
    (k : ℕ) :
    c4Coeff μ a b k =
      ∑ s ∈ c4Subsets p k,
        principalMinor
          (c3MomentMatrix μ b a) s := by
  unfold c4Coeff
  have hk : (k.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.factorial_ne_zero k)
  apply (div_eq_iff hk).mpr
  rw [c4_integral_det_eq_factorial_sum μ a b h k,
    mul_comm]

/-- Zeroth coefficient is exactly one. -/
theorem c4_coeff_zero
    (a b : Fin p → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => b i y * a j y) μ) :
    c4Coeff μ a b 0 = 1 := by
  rw [c4_coeff_eq μ a b h 0]
  simp [c4Subsets, principalMinor_empty]

/-- Every coefficient above the finite rank vanishes. -/
theorem c4_coeff_above_rank
    (a b : Fin p → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => b i y * a j y) μ)
    (hk : p < k) :
    c4Coeff μ a b k = 0 := by
  rw [c4_coeff_eq μ a b h k]
  have hs : c4Subsets p k = ∅ := by
    apply Finset.powersetCard_eq_empty.mpr
    simpa using hk
  rw [hs, Finset.sum_empty]

/-- The entire series is finite and exact. -/
theorem c4_finite_fredholm
    (a b : Fin p → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => b i y * a j y) μ) :
    (1 + c3MomentMatrix μ b a).det =
      ∑ k ∈ Finset.range (p + 1),
        c4Coeff μ a b k := by
  rw [det_one_add_eq_sum_principalMinors]
  have hcard (s : Finset (Fin p)) :
      s.card ∈ Finset.range (p + 1) := by
    have hs : s.card ≤ p := by
      simpa using
        Finset.card_le_card (Finset.subset_univ s)
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le hs)
  have hfilter (j : ℕ) :
      (Finset.univ : Finset (Finset (Fin p))).filter
        (fun s => s.card = j) =
      c4Subsets p j := by
    ext s
    simp [c4Subsets, Finset.mem_powersetCard]
  calc
    _ = ∑ j ∈ Finset.range (p + 1),
          ∑ s ∈
            (Finset.univ :
              Finset (Finset (Fin p))).filter
                (fun s => s.card = j),
            principalMinor
              (c3MomentMatrix μ b a) s :=
      (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ :
          Finset (Finset (Fin p))))
        (t := Finset.range (p + 1))
        (g := fun s : Finset (Fin p) => s.card)
        (fun s _ => hcard s)
        (principalMinor
          (c3MomentMatrix μ b a))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hfilter, ← c4_coeff_eq μ a b h j]

end Integration

def c4Contract
    (B : Matrix (Fin p) (Fin p) ℂ)
    (b : Fin p → α → ℂ) :
    Fin p → α → ℂ :=
  fun i x => ∑ j, B i j * b j x

section Contraction

variable (μ : Measure α) [SigmaFinite μ]

theorem c4_contract_integrable
    (B : Matrix (Fin p) (Fin p) ℂ)
    (a b : Fin p → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => b i y * a j y) μ) :
    ∀ i j,
      Integrable
        (fun y => c4Contract B b i y * a j y) μ := by
  intro i j
  have he :
      (fun y => c4Contract B b i y * a j y) =
        (fun y =>
          ∑ l, B i l * (b l y * a j y)) := by
    funext y
    simp only [c4Contract, Finset.sum_mul, mul_assoc]
  rw [he]
  exact integrable_finsetSum _
    (fun l _ => (h l j).const_mul (B i l))

/-- The contracted moments are exactly B times
the original moment matrix. -/
theorem c4_contract_moment
    (B : Matrix (Fin p) (Fin p) ℂ)
    (a b : Fin p → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => b i y * a j y) μ) :
    c3MomentMatrix μ (c4Contract B b) a =
      B * c3MomentMatrix μ b a := by
  ext i j
  change
    (∫ y, c4Contract B b i y * a j y ∂μ) =
      (B * c3MomentMatrix μ b a) i j
  rw [Matrix.mul_apply]
  simp only [c4Contract, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _
    (fun l _ => (h l j).const_mul (B i l))]
  simp only [integral_const_mul,
    c3MomentMatrix, Matrix.of_apply]

/-- Exact Fredholm expansion of the determinant
ratio with its actual inverse moment matrix. -/
theorem c4_ratio
    (A : Matrix (Fin p) (Fin p) ℂ)
    (hA : A.det ≠ 0)
    (a b : Fin p → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => b i y * a j y) μ) :
    (A + c3MomentMatrix μ b a).det / A.det =
      ∑ k ∈ Finset.range (p + 1),
        c4Coeff μ a (c4Contract A⁻¹ b) k := by
  rw [det_add_div_det _ _ hA]
  rw [← c4_contract_moment μ A⁻¹ a b h]
  exact c4_finite_fredholm μ
    a (c4Contract A⁻¹ b)
    (c4_contract_integrable μ A⁻¹ a b h)

end Contraction

def c4Weighted
    (w : α → ℂ)
    (b : Fin p → α → ℂ) :
    Fin p → α → ℂ :=
  fun i x => w x * b i x

theorem c4_contract_weight
    (B : Matrix (Fin p) (Fin p) ℂ)
    (w : α → ℂ)
    (b : Fin p → α → ℂ) :
    c4Contract B (c4Weighted w b) =
      c4Weighted w (c4Contract B b) := by
  funext i x
  simp only [c4Contract, c4Weighted, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ac_rfl

/-- Extract the weight from every kernel column. -/
theorem c4_kernel_weight_det
    (a b : Fin p → α → ℂ)
    (w : α → ℂ)
    (x : Fin k → α) :
    (c4KernelMatrix a (c4Weighted w b) x).det =
      (c4KernelMatrix a b x).det *
        (∏ j, w (x j)) := by
  have he :
      c4KernelMatrix a (c4Weighted w b) x =
        Matrix.of
          (fun i j : Fin k =>
            w (x j) * c4KernelMatrix a b x i j) := by
    ext i j
    simp only [c4KernelMatrix, c4Kernel,
      Matrix.of_apply, c4Weighted, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ac_rfl
  rw [he, Matrix.det_mul_row, mul_comm]

/-- Weighted finite-rank Fredholm formula
for an actual determinant ratio. -/
theorem c4_ratio_weighted
    (μ : Measure α) [SigmaFinite μ]
    (A : Matrix (Fin p) (Fin p) ℂ)
    (hA : A.det ≠ 0)
    (a b : Fin p → α → ℂ)
    (w : α → ℂ)
    (h : ∀ i j,
      Integrable
        (fun y => (w y * b i y) * a j y) μ) :
    (A + c3MomentMatrix μ
      (c4Weighted w b) a).det / A.det =
      ∑ k ∈ Finset.range (p + 1),
        (∫ x : Fin k → α,
          (c4KernelMatrix
            a (c4Contract A⁻¹ b) x).det *
              (∏ j, w (x j))
          ∂(Measure.pi (fun _ : Fin k => μ))) /
            (k.factorial : ℂ) := by
  have H :=
    c4_ratio μ A hA a (c4Weighted w b) h
  simpa only [c4Coeff,
    c4_contract_weight,
    c4_kernel_weight_det] using H

end

end Nuttall.DeficitII
