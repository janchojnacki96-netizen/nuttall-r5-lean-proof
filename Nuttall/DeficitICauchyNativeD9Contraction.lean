import Nuttall.DeficitICauchyActualRefinedMatrixCertificate
import Nuttall.DeficitICauchyNativeRowOperatorNorm
import Nuttall.DeficitICauchyNativeRowSmallNorm
import Nuttall.DeficitID9QuantitativeGate

/-! Apply the checked D9 scalar gate to the norm of the genuine
native Cauchy matrix. Parseval lifts the scalar norm to rows without
a second count or dimension penalty. The only √2 loss is the
physical matrix right multiplication in the pointwise jump. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.Operator

namespace Nuttall.DeficitI

theorem D8NativeMatrixCertificate.d9_rows_eq_zero
    {ι : Type*} [Fintype ι] {A : ι → CauchyAnalyticSource} {ε : ι → ℝ}
    {D : ℝ → ℝ → ι → CauchyArcOp} {P : ι → CauchyArcOp}
    {T : ℝ → ℝ → CauchyPaddedBlocks ι}
    {q ρ aL aV Ap Am BL BV C8 : ℝ}
    (certificate : D8NativeMatrixCertificate A ε D P (C8*(ρ^2)⁻¹) T)
    (budget : D9ScalarBudget q ρ aL aV Ap Am BL BV C8)
    (Δ : ι → ℝ → D8JumpMatrix)
    (hcases : ∀ i, ∀ᵐ s ∂volume.restrict (A i).support,
      d9FourJumpBounds q ρ aL aV Ap Am BL BV ‖Δ i s‖)
    (Hminus : ι → ℝ → D8Row) {h g : D8TraceRows ι (Fin 2)}
    (hfixed : h = d8TraceRowAssemble (T 0 (-1)) g)
    (hpad : ∀ i, (A i).support.indicator (Hminus i) =ᵐ[volume] (h.ofLp i : ℝ → D8Row))
    (hjump : ∀ i, (g.ofLp i : ℝ → D8Row) =ᵐ[volume]
      fun s => d8RowMul (h.ofLp i s) (Δ i s)) :
    h = 0 ∧ g = 0 := by
  let C := d9JumpConstant Ap Am BL BV
  let δ := d9RowBudget q ρ C
  let L := d8TraceRowAssemble (κ := Fin 2) (T 0 (-1))
  have hδ : 0 ≤ δ := mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg budget.hC (mul_nonneg budget.hq.le (sq_nonneg ρ)))
  have hL : ‖L‖ ≤ C8/ρ^2 := by
    refine (d8TraceRowAssemble_norm_le_scalar (κ := Fin 2) (T 0 (-1))).trans ?_
    simpa only [div_eq_mul_inv] using certificate.normBound 0 (-1) (Or.inr rfl)
  have hsmall : ‖L‖*δ < 1 :=
    ((mul_le_mul_of_nonneg_right hL hδ).trans budget.half).trans_lt (by norm_num)
  have hRow (i : ι) : ∀ᵐ s ∂(volume : Measure ℝ), ‖g.ofLp i s‖ ≤ δ*‖h.ofLp i s‖ := by
    have hCase := (ae_restrict_iff' (A i).support_measurable).1 (hcases i)
    filter_upwards [hCase,hpad i,hjump i] with s hc hp hg
    by_cases hs : s ∈ (A i).support
    · rw [hg]
      exact d8_row_mul_norm_le_of_bound (h.ofLp i s) (Δ i s) (C/(q*ρ^2))
        (budget.matrix_bound _ (hc hs))
    · have hzero : h.ofLp i s = 0 := hp.symm.trans (indicator_of_notMem hs _)
      have hmul : d8RowMul (0 : D8Row) (Δ i s) = 0 := by
        apply PiLp.ext
        intro k
        simp [d8RowMul_apply]
      rw [hg,hzero,hmul,norm_zero,mul_zero]
  exact d8TraceRows_eq_zero_of_smallNorm L hδ hfixed hRow hsmall

end Nuttall.DeficitI
