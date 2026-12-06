import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Tuple.Sort

namespace Nuttall

open scoped BigOperators

noncomputable def tripleDeterminant {n : ℕ} (p q : Fin n → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ) (x y : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j : Fin n => p i (x j))).det *
  (Matrix.of (fun i j : Fin n => F (x i) (y j))).det *
  (Matrix.of (fun i j : Fin n => q j (y i))).det

/-- Each permutation contributes its sign twice in the product. -/
theorem tripleDeterminant_permute {n : ℕ} (p q : Fin n → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (x y : Fin n → ℝ) (σ τ : Equiv.Perm (Fin n)) :
    tripleDeterminant p q F (x ∘ σ) (y ∘ τ) = tripleDeterminant p q F x y := by
  let A := Matrix.of (fun i j : Fin n => p i (x j))
  let C := Matrix.of (fun i j : Fin n => F (x i) (y j))
  let B := Matrix.of (fun i j : Fin n => q j (y i))
  have hA : Matrix.of (fun i j : Fin n => p i ((x ∘ σ) j)) = A.submatrix id σ := by
    ext i j
    rfl
  have hC : Matrix.of (fun i j : Fin n => F ((x ∘ σ) i) ((y ∘ τ) j)) =
      (C.submatrix σ id).submatrix id τ := by
    ext i j
    rfl
  have hB : Matrix.of (fun i j : Fin n => q j ((y ∘ τ) i)) = B.submatrix τ id := by
    ext i j
    rfl
  unfold tripleDeterminant
  rw [hA,hC,hB,Matrix.det_permute',Matrix.det_permute',Matrix.det_permute,Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with ht | ht <;>
    simp [hs,ht,A,B,C] <;> ring

/-- Pointwise positivity on the ordered chambers extends to nonnegativity
throughout the positive product orthant. Ties kill one of the outer
determinants, so there is no need to discard a null set. -/
theorem tripleDeterminant_nonneg_of_ordered {n : ℕ}
    (p q : Fin n → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hpos : ∀ x y : Fin n → ℝ, StrictMono x → StrictMono y →
      (∀ i, 0 < x i) → (∀ j, 0 < y j) → 0 < tripleDeterminant p q F x y)
    (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    0 ≤ tripleDeterminant p q F x y := by
  by_cases hxi : Function.Injective x
  · by_cases hyi : Function.Injective y
    · have hxm := (Tuple.monotone_sort x).strictMono_of_injective (hxi.comp (Tuple.sort x).injective)
      have hym := (Tuple.monotone_sort y).strictMono_of_injective (hyi.comp (Tuple.sort y).injective)
      have H := hpos (x ∘ Tuple.sort x) (y ∘ Tuple.sort y) hxm hym
        (fun i => hx _) (fun i => hy _)
      rw [tripleDeterminant_permute] at H
      exact H.le
    · obtain ⟨i,j,hij,hneq⟩ := Function.not_injective_iff.mp hyi
      have hb : (Matrix.of (fun i j : Fin n => q j (y i))).det = 0 := by
        apply Matrix.det_zero_of_row_eq hneq
        funext k
        simp [Matrix.of_apply,hij]
      simp [tripleDeterminant,hb]
  · obtain ⟨i,j,hij,hneq⟩ := Function.not_injective_iff.mp hxi
    have ha : (Matrix.of (fun i j : Fin n => p i (x j))).det = 0 := by
      exact Matrix.det_zero_of_column_eq hneq (fun k => by simp [Matrix.of_apply,hij])
    simp [tripleDeterminant,ha]

#print axioms tripleDeterminant_permute
#print axioms tripleDeterminant_nonneg_of_ordered

end Nuttall
