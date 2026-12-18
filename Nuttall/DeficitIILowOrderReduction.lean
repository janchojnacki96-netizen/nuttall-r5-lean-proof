import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Nuttall.DeficitII

noncomputable section

variable {α : Type*}

def c7Matrix
    (K : α → α → ℂ)
    (x : Fin 2 → α) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => K (x i) (x j)

def c7PairDet
    (K : α → α → ℂ)
    (a b : α) : ℂ :=
  K a a * K b b - K a b * K b a

theorem c7_det_eq_pair
    (K : α → α → ℂ)
    (x : Fin 2 → α) :
    (c7Matrix K x).det =
      c7PairDet K (x 0) (x 1) := by
  simp [c7Matrix, c7PairDet, Matrix.det_fin_two]

/-- Simultaneous exchange of both kernel arguments. -/
theorem c7_pair_swap
    (K : α → α → ℂ)
    (a b : α) :
    c7PairDet K a b = c7PairDet K b a := by
  unfold c7PairDet
  ring

/-- Two identical sampling points give zero determinant. -/
theorem c7_pair_same
    (K : α → α → ℂ)
    (a : α) :
    c7PairDet K a a = 0 := by
  simp [c7PairDet]

/-- Error of a product of two bounded complex entries. -/
theorem c7_mul_diff
    (a b c d : ℂ)
    (M η : ℝ)
    (hM : 0 ≤ M)
    (hη : 0 ≤ η)
    (ha : ‖a‖ ≤ M)
    (hd : ‖d‖ ≤ M)
    (hac : ‖a - c‖ ≤ η)
    (hbd : ‖b - d‖ ≤ η) :
    ‖a * b - c * d‖ ≤ 2 * M * η := by
  have he :
      a * b - c * d =
        a * (b - d) + (a - c) * d := by
    ring
  rw [he]
  calc
    _ ≤ ‖a * (b - d)‖ + ‖(a - c) * d‖ :=
      norm_add_le _ _
    _ ≤ M * η + η * M := by
      rw [norm_mul, norm_mul]
      exact add_le_add
        (mul_le_mul ha hbd (norm_nonneg _) hM)
        (mul_le_mul hac hd (norm_nonneg _) hη)
    _ = _ := by ring

/-- Entrywise perturbation bound for a 2×2 determinant. -/
theorem c7_det_perturb
    (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (M η : ℝ)
    (hM : 0 ≤ M)
    (hη : 0 ≤ η)
    (hA : ∀ i j, ‖A i j‖ ≤ M)
    (hB : ∀ i j, ‖B i j‖ ≤ M)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ η) :
    ‖A.det - B.det‖ ≤ 4 * M * η := by
  simp only [Matrix.det_fin_two]
  have he :
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) -
        (B 0 0 * B 1 1 - B 0 1 * B 1 0) =
      (A 0 0 * A 1 1 - B 0 0 * B 1 1) -
        (A 0 1 * A 1 0 - B 0 1 * B 1 0) := by
    ring
  rw [he]
  calc
    _ ≤
        ‖A 0 0 * A 1 1 - B 0 0 * B 1 1‖ +
        ‖A 0 1 * A 1 0 - B 0 1 * B 1 0‖ :=
      norm_sub_le _ _
    _ ≤ 2 * M * η + 2 * M * η :=
      add_le_add
        (c7_mul_diff
          (A 0 0) (A 1 1)
          (B 0 0) (B 1 1)
          M η hM hη
          (hA 0 0) (hB 1 1)
          (hAB 0 0) (hAB 1 1))
        (c7_mul_diff
          (A 0 1) (A 1 0)
          (B 0 1) (B 1 0)
          M η hM hη
          (hA 0 1) (hB 1 0)
          (hAB 0 1) (hAB 1 0))
    _ = _ := by ring

/-- Freeze both sampling points at their centers.
Each argument contributes at most Lδ to each entry. -/
theorem c7_center_bound
    (K : α → α → ℂ)
    (x c : Fin 2 → α)
    (M L δ : ℝ)
    (hM : 0 ≤ M)
    (hLδ : 0 ≤ L * δ)
    (hx : ∀ i j, ‖K (x i) (x j)‖ ≤ M)
    (hc : ∀ i j, ‖K (c i) (c j)‖ ≤ M)
    (hleft : ∀ i j,
      ‖K (x i) (x j) -
        K (c i) (x j)‖ ≤ L * δ)
    (hright : ∀ i j,
      ‖K (c i) (x j) -
        K (c i) (c j)‖ ≤ L * δ) :
    ‖(c7Matrix K x).det -
      (c7Matrix K c).det‖ ≤
      8 * M * L * δ := by
  have hAB : ∀ i j,
      ‖c7Matrix K x i j -
        c7Matrix K c i j‖ ≤
        2 * (L * δ) := by
    intro i j
    change
      ‖K (x i) (x j) -
        K (c i) (c j)‖ ≤ 2 * (L * δ)
    have he :
        K (x i) (x j) - K (c i) (c j) =
          (K (x i) (x j) - K (c i) (x j)) +
          (K (c i) (x j) - K (c i) (c j)) := by
      ring
    rw [he]
    calc
      _ ≤
          ‖K (x i) (x j) - K (c i) (x j)‖ +
          ‖K (c i) (x j) - K (c i) (c j)‖ :=
        norm_add_le _ _
      _ ≤ L * δ + L * δ :=
        add_le_add (hleft i j) (hright i j)
      _ = _ := by ring
  calc
    _ ≤ 4 * M * (2 * (L * δ)) :=
      c7_det_perturb
        (c7Matrix K x) (c7Matrix K c)
        M (2 * (L * δ)) hM
        (mul_nonneg (by norm_num) hLδ)
        hx hc hAB
    _ = _ := by ring

/-- Exact subtraction of the first row
from the second row. -/
theorem c7_det_subtract_first_row
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.det =
      A 0 0 * (A 1 1 - A 0 1) -
      A 0 1 * (A 1 0 - A 0 0) := by
  rw [Matrix.det_fin_two]
  ring

/-- Both points are in the same saddle window.
Only first-argument control is needed. -/
theorem c7_same_side_bound
    (K : α → α → ℂ)
    (x : Fin 2 → α)
    (a : α)
    (M L δ : ℝ)
    (hM : 0 ≤ M)
    (hbase : ∀ i j, ‖K (x i) (x j)‖ ≤ M)
    (hnear : ∀ i j,
      ‖K (x i) (x j) -
        K a (x j)‖ ≤ L * δ) :
    ‖(c7Matrix K x).det‖ ≤
      4 * M * L * δ := by
  have hr (j : Fin 2) :
      ‖K (x 1) (x j) -
        K (x 0) (x j)‖ ≤
        2 * (L * δ) := by
    have he :
        K (x 1) (x j) - K (x 0) (x j) =
          (K (x 1) (x j) - K a (x j)) -
          (K (x 0) (x j) - K a (x j)) := by
      ring
    rw [he]
    calc
      _ ≤
          ‖K (x 1) (x j) - K a (x j)‖ +
          ‖K (x 0) (x j) - K a (x j)‖ :=
        norm_sub_le _ _
      _ ≤ L * δ + L * δ :=
        add_le_add (hnear 1 j) (hnear 0 j)
      _ = _ := by ring
  rw [c7_det_subtract_first_row]
  change
    ‖K (x 0) (x 0) *
        (K (x 1) (x 1) - K (x 0) (x 1)) -
      K (x 0) (x 1) *
        (K (x 1) (x 0) - K (x 0) (x 0))‖ ≤ _
  calc
    _ ≤
        ‖K (x 0) (x 0) *
          (K (x 1) (x 1) - K (x 0) (x 1))‖ +
        ‖K (x 0) (x 1) *
          (K (x 1) (x 0) - K (x 0) (x 0))‖ :=
      norm_sub_le _ _
    _ ≤ M * (2 * (L * δ)) +
          M * (2 * (L * δ)) := by
      rw [norm_mul, norm_mul]
      exact add_le_add
        (mul_le_mul (hbase 0 0) (hr 1)
          (norm_nonneg _) hM)
        (mul_le_mul (hbase 0 1) (hr 0)
          (norm_nonneg _) hM)
    _ = _ := by ring

/-- Global bound, including configurations
with one or two far points. -/
theorem c7_global_bound
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (M : ℝ)
    (hM : 0 ≤ M)
    (hA : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ 2 * M ^ 2 := by
  rw [Matrix.det_fin_two]
  calc
    _ ≤ ‖A 0 0 * A 1 1‖ +
          ‖A 0 1 * A 1 0‖ :=
      norm_sub_le _ _
    _ ≤ M * M + M * M := by
      rw [norm_mul, norm_mul]
      exact add_le_add
        (mul_le_mul (hA 0 0) (hA 1 1)
          (norm_nonneg _) hM)
        (mul_le_mul (hA 0 1) (hA 1 0)
          (norm_nonneg _) hM)
    _ = _ := by ring

end

end Nuttall.DeficitII
