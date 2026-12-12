import Nuttall.DeficitIILowOrderReduction
import Mathlib.Tactic.Positivity

namespace Nuttall.DeficitII

noncomputable section

def c11Columns
    (u v : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if j = 0 then u i else v i

theorem c11_columns_error
    (u v U V : Fin 2 → ℂ)
    (J ξ : ℝ)
    (hJ : 0 ≤ J)
    (hξ : 0 ≤ ξ)
    (hu : ∀ i, ‖u i‖ ≤ J)
    (hv : ∀ i, ‖v i‖ ≤ J)
    (hU : ∀ i, ‖U i‖ ≤ J)
    (hV : ∀ i, ‖V i‖ ≤ J)
    (huU : ∀ i, ‖u i - U i‖ ≤ ξ)
    (hvV : ∀ i, ‖v i - V i‖ ≤ ξ) :
    ‖(c11Columns u v).det -
      (c11Columns U V).det‖ ≤
      4 * J * ξ := by
  apply c7_det_perturb
    (c11Columns u v) (c11Columns U V)
    J ξ hJ hξ
  · intro i j
    by_cases hj : j = 0
    · simpa [c11Columns, hj] using hu i
    · simpa [c11Columns, hj] using hv i
  · intro i j
    by_cases hj : j = 0
    · simpa [c11Columns, hj] using hU i
    · simpa [c11Columns, hj] using hV i
  · intro i j
    by_cases hj : j = 0
    · simpa [c11Columns, hj] using huU i
    · simpa [c11Columns, hj] using hvV i

/-- Actual kernel from values and first derivatives
at the two saddle points. -/
def c11JetMatrix
    (z : Fin 2 → ℂ)
    (u du : Fin 2 → Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = j then
      (c11Columns (u i) (du i)).det
    else
      (c11Columns (u i) (u j)).det /
        (z j - z i)

/-- Convert the column/derivative error
to all four actual kernel entry errors. -/
theorem c11_kernel_jet_error
    (z : Fin 2 → ℂ)
    (u du v dv : Fin 2 → Fin 2 → ℂ)
    (J ξ : ℝ)
    (hJ : 0 ≤ J)
    (hξ : 0 ≤ ξ)
    (hu : ∀ i r, ‖u i r‖ ≤ J)
    (hdu : ∀ i r, ‖du i r‖ ≤ J)
    (hv : ∀ i r, ‖v i r‖ ≤ J)
    (hdv : ∀ i r, ‖dv i r‖ ≤ J)
    (he : ∀ i r, ‖u i r - v i r‖ ≤ ξ)
    (hde : ∀ i r, ‖du i r - dv i r‖ ≤ ξ)
    (hgap : ∀ i j, i ≠ j →
      1 ≤ ‖z j - z i‖) :
    ∀ i j,
      ‖c11JetMatrix z u du i j -
        c11JetMatrix z v dv i j‖ ≤
        4 * J * ξ := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [c11JetMatrix,
      Matrix.of_apply, if_pos rfl]
    exact c11_columns_error
      (u i) (du i) (v i) (dv i)
      J ξ hJ hξ
      (hu i) (hdu i) (hv i) (hdv i)
      (he i) (hde i)
  · simp only [c11JetMatrix,
      Matrix.of_apply, if_neg hij]
    rw [← sub_div, norm_div]

    have hb :=
      c11_columns_error
        (u i) (u j) (v i) (v j)
        J ξ hJ hξ
        (hu i) (hu j) (hv i) (hv j)
        (he i) (he j)

    have hg := hgap i j hij

    apply (div_le_iff₀
      (lt_of_lt_of_le zero_lt_one hg)).mpr

    exact hb.trans
      (le_mul_of_one_le_right
        (by positivity) hg)

end

end Nuttall.DeficitII
