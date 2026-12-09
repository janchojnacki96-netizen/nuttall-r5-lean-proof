import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FunProp

namespace Nuttall

open MeasureTheory Set
open scoped ENNReal

/-- Tonelli in polar coordinates. Using a nonnegative integrand
avoids assuming the finiteness of the Gaussian moment at this step. -/
theorem bargmann_lintegral_polar (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : ℂ, f z) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r *
        (∫⁻ θ : ℝ in Ioo (-Real.pi) Real.pi,
          f (Complex.polarCoord.symm (r,θ))) := by
  have hc : Continuous (Complex.polarCoord.symm : ℝ×ℝ → ℂ) := by
    have H : (Complex.polarCoord.symm : ℝ×ℝ → ℂ) =
        fun p : ℝ×ℝ => (p.1:ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
      funext Complex.polarCoord_symm_apply
    rw [H]
    fun_prop
  have hθ (r : ℝ) : Measurable
      (fun θ : ℝ => f (Complex.polarCoord.symm (r,θ))) :=
    hf.comp (hc.measurable.comp (measurable_const.prodMk measurable_id))
  rw [← Complex.lintegral_comp_polarCoord_symm]
  change (∫⁻ p : ℝ×ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p)) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hw : Measurable (fun z : ℝ×ℝ =>
      ENNReal.ofReal z.1 * f (Complex.polarCoord.symm z)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp hc.measurable)
  rw [lintegral_prod _ hw.aemeasurable]
  apply lintegral_congr
  intro r
  change (∫⁻ θ : ℝ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
    f (Complex.polarCoord.symm (r,θ))) = _
  exact lintegral_const_mul (ENNReal.ofReal r) (hθ r)

#print axioms bargmann_lintegral_polar

end Nuttall
