import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

open MeasureTheory Set

/-- Transferring a finite half-period approximation to the actual
half-line moment consumes one real-tail budget and the integral of
the pointwise periodization-image budget. No claim about the concrete
theta tail or image estimates is inferred by this theorem. -/
theorem norm_halfline_sub_halfPeriod_le
    {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0:ℝ))) (hg : IntervalIntegrable g volume 0 (T/2))
    {R I : ℝ}
    (hTail : ‖∫ x in Ioi (T/2), f x‖ ≤ R)
    (hImages : ∀ x ∈ uIoc (0:ℝ) (T/2), ‖f x-g x‖ ≤ I) :
    ‖(∫ x in Ioi (0:ℝ), f x)-(∫ x in (0:ℝ)..T/2, g x)‖ ≤ R+(T/2)*I := by
  have hp : (0:ℝ) ≤ T/2 := by positivity
  have hf' : IntervalIntegrable f volume 0 (T/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp]
    exact hf.mono_set Ioc_subset_Ioi_self
  have hu := intervalIntegral.integral_interval_add_Ioi hf
    (hf.mono_set (Ioi_subset_Ioi hp))
  have hd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x => f x-g x) (a:=(0:ℝ)) (b:=T/2) hImages
  rw [intervalIntegral.integral_sub hf' hg, sub_zero, abs_of_nonneg hp, mul_comm I] at hd
  rw [← hu, add_comm, add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add hTail hd)

/-- Independently bounded arithmetic and analytic errors can be composed
without replacing either component by an assumed enclosure on the answer. -/
theorem norm_halfline_sub_fourierApprox_le
    {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0:ℝ))) (hg : IntervalIntegrable g volume 0 (T/2))
    {R I Q : ℝ} {a : ℂ}
    (hTail : ‖∫ x in Ioi (T/2), f x‖ ≤ R)
    (hImages : ∀ x ∈ uIoc (0:ℝ) (T/2), ‖f x-g x‖ ≤ I)
    (hApprox : ‖(∫ x in (0:ℝ)..T/2, g x)-a‖ ≤ Q) :
    ‖(∫ x in Ioi (0:ℝ), f x)-a‖ ≤ R+(T/2)*I+Q := by
  calc
    _ ≤ ‖(∫ x in Ioi (0:ℝ), f x)-(∫ x in (0:ℝ)..T/2, g x)‖ +
      ‖(∫ x in (0:ℝ)..T/2, g x)-a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (norm_halfline_sub_halfPeriod_le hT hf hg hTail hImages) hApprox

#print axioms norm_halfline_sub_fourierApprox_le

end Nuttall
