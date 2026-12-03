import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace Nuttall

open MeasureTheory Set
open scoped ENNReal

variable {T : ℝ} [Fact (0 < T)]

/-- Move the second radial integral past the first angular integral.
Tonelli only needs measurability here, not a prior bound on the Gaussian. -/
theorem bargmann_polar_tonelli_reorder
    (F : AddCircle T → ℝ → AddCircle T → ℝ≥0∞)
    (hF : Measurable (fun p : (AddCircle T × ℝ) × AddCircle T =>
      F p.1.1 p.1.2 p.2))
    (b : ℝ → ℝ≥0∞) (hb : Measurable b) :
    (∫⁻ θ : AddCircle T, (∫⁻ s : ℝ in Ioi (0 : ℝ), b s *
      (∫⁻ φ : AddCircle T, F θ s φ ∂AddCircle.haarAddCircle)) ∂AddCircle.haarAddCircle) =
    ∫⁻ s : ℝ in Ioi 0, b s *
      (∫⁻ z : AddCircle T × AddCircle T, F z.1 s z.2
        ∂((@AddCircle.haarAddCircle T _).prod (@AddCircle.haarAddCircle T _))) := by
  let μ : Measure (AddCircle T) := AddCircle.haarAddCircle
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have h : Measurable (fun p : AddCircle T × ℝ =>
      b p.2 * ∫⁻ φ, F p.1 p.2 φ ∂μ) :=
    (hb.comp measurable_snd).mul (hF.lintegral_prod_right' (ν:=μ))
  rw [lintegral_lintegral_swap (μ:=μ) (ν:=ν)
    (f:=fun θ s => b s*(∫⁻ φ, F θ s φ ∂μ)) h.aemeasurable]
  apply lintegral_congr
  intro s
  have E : Measurable (fun z : AddCircle T × AddCircle T => F z.1 s z.2) :=
    hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_const_mul _ (E.lintegral_prod_right' (ν:=μ)),
    lintegral_prod _ E.aemeasurable]

#print axioms bargmann_polar_tonelli_reorder

end Nuttall
