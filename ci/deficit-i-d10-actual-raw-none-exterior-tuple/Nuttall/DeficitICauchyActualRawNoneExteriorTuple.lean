import Nuttall.DeficitICauchyNativeCentralMiddlePaneH

/-! The unselected lens label is exactly the existing exterior row.
This is an algebraic equality at the same coefficient vector, gauge
and point, not identification of a global H selector. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open scoped Matrix Topology

set_option autoImplicit false

/-- None switches off the lens shear before the same right outer
multiplication. The two D8Row coordinates are exactly the existing
exterior tuple, in their original order. -/
theorem d8ActualMellinLipRawRow_none_coordinates_eq_exteriorRow
    (q p : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell w : ℂ) :
    let row := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell none w
    (row.ofLp 0, row.ofLp 1) = physicalMellinExteriorRow q p a b u h R lam d ε χ c ell w := by
  let U := physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w
  let N := physicalMellinOuterModelInv a b d χ w
  have hU : physicalMellinLensRow none q p a b u h R lam d ε χ c ell w = ![U.1, U.2] := by
    simp [physicalMellinLensRow, physicalSLensCoefficient, U]
  have hVec : ((![U.1, U.2] ᵥ* N) 0, (![U.1, U.2] ᵥ* N) 1) =
      (U.1*N 0 0+U.2*N 1 0, U.1*N 0 1+U.2*N 1 1) := by
    simp [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  simpa only [d8ActualMellinLipRawRow, WithLp.ofLp_toLp, hU,
    physicalMellinExteriorRow, U, N] using hVec

/-- If the assembled H is eventually the literal none row on the
real exterior, it supplies precisely the exterior tuple receipt
needed by the terminal contradiction. No geometric classification
or choice of H is made in this algebraic adapter. -/
theorem d8ActualMellinLipRawRow_none_real_tail_receipt
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ}
    {c : Fin p → ℂ} {ell : ℂ} {Sasm : Set ℂ} {H : ℂ → D8Row}
    (hRaw : ∀ᶠ x : ℝ in atTop,
      let w := (x : ℂ)
      w ∉ Sasm ∧ H w = d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell none w) :
    ∀ᶠ x : ℝ in atTop,
      let w := (x : ℂ)
      w ∉ Sasm ∧ ((H w).ofLp 0, (H w).ofLp 1) =
        physicalMellinExteriorRow q p a b u h R lam d ε χ c ell w := by
  filter_upwards [hRaw] with x hx
  change (x : ℂ) ∉ Sasm ∧ H (x : ℂ) =
    d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell none (x : ℂ) at hx
  refine ⟨hx.1, ?_⟩
  simpa only [hx.2] using
    d8ActualMellinLipRawRow_none_coordinates_eq_exteriorRow q p a b u h R lam d ε χ c ell (x : ℂ)

end Nuttall.DeficitI
