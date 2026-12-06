import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Nuttall

open MeasureTheory Filter

/-- An absolutely summable family of coefficients can be integrated
against modes uniformly bounded by one on a finite measure space.
This is the infinite-series analogue of the finite half-period sum. -/
theorem integral_tsum_bounded_fourier_modes {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) [IsFiniteMeasure μ]
    (c : ι → ℂ) (mode : ι → X → ℂ) (hC : Summable (fun i => ‖c i‖))
    (hM : ∀ i, AEStronglyMeasurable (mode i) μ)
    (hB : ∀ i, ∀ᵐ x ∂μ, ‖mode i x‖ ≤ 1) :
    (∫ x, ∑' i, c i*mode i x ∂μ) = ∑' i, (∫ x, mode i x ∂μ)*c i := by
  let F (i : ι) (x : X) := c i*mode i x
  have hb (i : ι) : ∀ᵐ x ∂μ, ‖F i x‖ ≤ ‖c i‖ := by
    filter_upwards [hB i] with x hx
    dsimp [F]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hx
  have hf (i : ι) : Integrable (F i) μ :=
    (integrable_const (‖c i‖)).mono' (aestronglyMeasurable_const.mul (hM i)) (hb i)
  have HI (i : ι) : (∫ x, ‖F i x‖ ∂μ) ≤ μ.real Set.univ*‖c i‖ := by
    refine (integral_mono_ae (hf i).norm (integrable_const _) (hb i)).trans_eq ?_
    rw [integral_const,smul_eq_mul]
  have hs : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) :=
    (hC.mul_left _).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) HI
  calc
    _ = ∑' i, ∫ x, F i x ∂μ := (integral_tsum_of_summable_integral_norm hf hs).symm
    _ = _ := by
      apply tsum_congr
      intro i
      dsimp [F]
      rw [integral_const_mul,mul_comm]

#print axioms integral_tsum_bounded_fourier_modes

end Nuttall
