import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Nuttall.DeficitII

open scoped BigOperators

noncomputable section

section Algebra

variable {ι R : Type*}
variable [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Subtract the representative row r i from
each selected row i, preserving all other rows. -/
def c5Reduce
    (A : Matrix ι ι R)
    (r : ι → ι)
    (s : Finset ι) :
    Matrix ι ι R :=
  Matrix.of fun i j =>
    if i ∈ s then A i j - A (r i) j
    else A i j

/-- Simultaneous row subtraction preserves the
determinant whenever representatives are preserved. -/
theorem c5_det_reduce
    (A : Matrix ι ι R)
    (r : ι → ι)
    (s : Finset ι)
    (h : ∀ i ∈ s, r i ∉ s) :
    (c5Reduce A r s).det = A.det := by
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      have he : c5Reduce A r ∅ = A := by
        ext i j
        simp [c5Reduce]
      rw [he]
  | @insert i s hi ih =>
      intro h

      have hir : r i ∉ insert i s :=
        h i (Finset.mem_insert.mpr (Or.inl rfl))

      have hne : i ≠ r i := by
        intro he
        exact hir
          (Finset.mem_insert.mpr (Or.inl he.symm))

      have hrs : r i ∉ s := by
        intro hr
        exact hir
          (Finset.mem_insert.mpr (Or.inr hr))

      have hsmall : ∀ j ∈ s, r j ∉ s := by
        intro j hj hr
        exact
          (h j
            (Finset.mem_insert.mpr (Or.inr hj)))
          (Finset.mem_insert.mpr (Or.inr hr))

      let B := c5Reduce A r s

      have hstep :
          c5Reduce A r (insert i s) =
            B.updateRow i
              (B i + (-1 : R) • B (r i)) := by
        ext j l
        by_cases hj : j = i
        · subst j
          rw [Matrix.updateRow_self, neg_one_smul]
          simp [c5Reduce, B, hi, hrs,
            sub_eq_add_neg]
        · rw [Matrix.updateRow_ne hj]
          simp [c5Reduce, B, hj]

      calc
        (c5Reduce A r (insert i s)).det =
            (B.updateRow i
              (B i + (-1 : R) • B (r i))).det :=
          congrArg Matrix.det hstep
        _ = B.det :=
          Matrix.det_updateRow_add_smul_self
            B hne (-1)
        _ = A.det := ih hsmall

/-- Two preserved saddle representatives.
Unselected rows may include arbitrary far rows. -/
theorem c5_det_two_anchors
    (A : Matrix ι ι R)
    (r : ι → ι)
    (s : Finset ι)
    (a b : ι)
    (ha : a ∉ s)
    (hb : b ∉ s)
    (hr : ∀ i ∈ s, r i = a ∨ r i = b) :
    (c5Reduce A r s).det = A.det := by
  apply c5_det_reduce
  intro i hi
  rcases hr i hi with hia | hib
  · rw [hia]
    exact ha
  · rw [hib]
    exact hb

end Algebra

section Quantitative

variable {k : ℕ}

/-- Row-dependent Leibniz bound.
The factorial cancels the Fredholm coefficient. -/
theorem c5_norm_det_row_bound
    (A : Matrix (Fin k) (Fin k) ℂ)
    (d : Fin k → ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ d i) :
    ‖A.det‖ ≤
      (k.factorial : ℝ) * ∏ i, d i := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k),
          ∏ i, d i := by
      apply Finset.sum_le_sum
      intro σ hσ
      have hsign :
          ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or
          (Equiv.Perm.sign σ) with hs | hs
        · simp [hs]
        · simp [hs]
      rw [norm_mul, hsign, one_mul, norm_prod]
      calc
        _ ≤ ∏ i, d (σ i) :=
          Finset.prod_le_prod₀
            (fun i _ => norm_nonneg _)
            (fun i _ => h (σ i) i)
        _ = ∏ i, d i :=
          Equiv.prod_comp σ d
    _ = _ := by
      simp [Fintype.card_perm, nsmul_eq_mul]

/-- Every reduced row contributes one additional
factor delta, uniformly in the matrix dimension. -/
theorem c5_norm_det_reduced_bound
    (A : Matrix (Fin k) (Fin k) ℂ)
    (r : Fin k → Fin k)
    (s : Finset (Fin k))
    (hkeep : ∀ i ∈ s, r i ∉ s)
    (C δ : ℝ)
    (hbase : ∀ i j, ‖A i j‖ ≤ C)
    (hsmall : ∀ i ∈ s, ∀ j,
      ‖A i j - A (r i) j‖ ≤ C * δ) :
    ‖A.det‖ ≤
      (k.factorial : ℝ) *
        (C ^ k * δ ^ s.card) := by
  let d : Fin k → ℝ :=
    fun i => C * (if i ∈ s then δ else 1)

  have hd : ∀ i j,
      ‖c5Reduce A r s i j‖ ≤ d i := by
    intro i j
    by_cases hi : i ∈ s
    · simpa [c5Reduce, d, hi] using
        hsmall i hi j
    · simpa [c5Reduce, d, hi] using
        hbase i j

  have hprod :
      (∏ i, d i) = C ^ k * δ ^ s.card := by
    change (∏ i : Fin k, C * (if i ∈ s then δ else 1)) = _
    rw [Finset.prod_mul_distrib]
    congr 1
    · simp
    · rw [← Finset.prod_filter]
      simp

  calc
    ‖A.det‖ = ‖(c5Reduce A r s).det‖ :=
      congrArg (fun z : ℂ => ‖z‖)
        (c5_det_reduce A r s hkeep).symm
    _ ≤ (k.factorial : ℝ) * ∏ i, d i :=
      c5_norm_det_row_bound _ d hd
    _ = _ := by rw [hprod]

end Quantitative

end

end Nuttall.DeficitII
