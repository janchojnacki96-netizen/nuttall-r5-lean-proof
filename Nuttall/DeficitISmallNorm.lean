module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-! The homogeneous small-norm step of §9 on arclength L². -/

public section

namespace Nuttall.DeficitI

open MeasureTheory

/-- `g` represents the jump density `h Δ`. The pointwise estimate allows a
matrix jump acting on rows and makes the choice of fibre norm explicit. -/
theorem cauchyTrace_eq_zero_of_smallNorm
    {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Cminus : Lp E 2 μ →L[ℂ] Lp E 2 μ) {h g : Lp E 2 μ} {δ : ℝ}
    (hfixed : h = Cminus g) (hjump : ∀ᵐ x ∂μ, ‖g x‖ ≤ δ * ‖h x‖)
    (hsmall : ‖Cminus‖ * δ < 1) : h = 0 ∧ g = 0 := by
  have hg := Lp.norm_le_mul_norm_of_ae_le_mul hjump
  have hh : ‖h‖ ≤ (‖Cminus‖ * δ) * ‖h‖ := calc
    ‖h‖ = ‖Cminus g‖ := congrArg norm hfixed
    _ ≤ ‖Cminus‖ * ‖g‖ := Cminus.le_opNorm g
    _ ≤ ‖Cminus‖ * (δ * ‖h‖) := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm
  have hz : h = 0 := by
    by_contra hn
    have hlt := mul_lt_mul_of_pos_right hsmall (norm_pos_iff.mpr hn)
    exact (not_lt_of_ge hh) (by simpa using hlt)
  exact ⟨hz, norm_le_zero_iff.mp (by simpa [hz] using hg)⟩

end Nuttall.DeficitI
