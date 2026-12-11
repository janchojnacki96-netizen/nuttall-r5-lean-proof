import Nuttall.DeficitICauchyBoundaryEquation

/-! The homogeneous small-norm implication on the actual finite Hilbert
sum of padded rows. The fibre L² estimate is summed in squares, not
in the supremum norm and not with any additional contour-cardinality
factor. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Nuttall.DeficitI

theorem d8TraceRows_norm_le_mul_of_ae
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {h g : D8TraceRows ι κ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hjump : ∀ i, ∀ᵐ s ∂(volume : Measure ℝ), ‖g.ofLp i s‖ ≤ δ*‖h.ofLp i s‖) :
    ‖g‖ ≤ δ*‖h‖ := by
  have hPiece (i : ι) : ‖g.ofLp i‖ ≤ δ*‖h.ofLp i‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul (hjump i)
  apply (sq_le_sq₀ (norm_nonneg g) (mul_nonneg hδ (norm_nonneg h))).mp
  calc
    ‖g‖^2 = ∑ i, ‖g.ofLp i‖^2 := cauchyContourL2_norm_sq g
    _ ≤ ∑ i, (δ*‖h.ofLp i‖)^2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hPiece i) 2)
    _ = (δ*‖h‖)^2 := by
      simp_rw [mul_pow]
      rw [← Finset.mul_sum,← cauchyContourL2_norm_sq h]

theorem d8TraceRows_eq_zero_of_smallNorm
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Cminus : D8TraceRows ι κ →L[ℂ] D8TraceRows ι κ)
    {h g : D8TraceRows ι κ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hfixed : h = Cminus g)
    (hjump : ∀ i, ∀ᵐ s ∂(volume : Measure ℝ), ‖g.ofLp i s‖ ≤ δ*‖h.ofLp i s‖)
    (hsmall : ‖Cminus‖*δ < 1) : h = 0 ∧ g = 0 := by
  have hg : ‖g‖ ≤ δ*‖h‖ := d8TraceRows_norm_le_mul_of_ae hδ hjump
  have hh : ‖h‖ ≤ (‖Cminus‖*δ)*‖h‖ := calc
    ‖h‖ = ‖Cminus g‖ := congrArg norm hfixed
    _ ≤ ‖Cminus‖*‖g‖ := Cminus.le_opNorm g
    _ ≤ ‖Cminus‖*(δ*‖h‖) := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm
  have hh0 : h = 0 := by
    by_contra hn
    have hlt := mul_lt_mul_of_pos_right hsmall (norm_pos_iff.mpr hn)
    exact (not_lt_of_ge hh) (by simpa only [one_mul] using hlt)
  exact ⟨hh0,norm_le_zero_iff.mp (by simpa only [hh0,norm_zero,mul_zero] using hg)⟩

end Nuttall.DeficitI
