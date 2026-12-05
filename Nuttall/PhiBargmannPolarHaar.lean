import Nuttall.PhiBargmannPolarMeasure
import Nuttall.PhiBargmannHaarAngular

namespace Nuttall

open MeasureTheory Set
open scoped ENNReal

/-- Polar decomposition using the same normalized circular
measure as the angular Bessel inequality. -/
theorem bargmann_lintegral_polar_haar (f : ℂ → ℝ≥0∞) (hf : Measurable f)
    [Fact (0 < 2*Real.pi)] :
    (∫⁻ z : ℂ, f z) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r *
        (ENNReal.ofReal (2*Real.pi) *
          ∫⁻ θ : AddCircle (2*Real.pi), f ((r:ℂ)*fourier 1 θ) ∂AddCircle.haarAddCircle) := by
  rw [bargmann_lintegral_polar f hf]
  congr 1
  funext r
  simp_rw [bargmann_polar_eq_fourier]
  rw [bargmann_lintegral_angular_haar (fun θ => f ((r:ℂ)*fourier 1 θ))]

#print axioms bargmann_lintegral_polar_haar

end Nuttall
