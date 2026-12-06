import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Nuttall

open MeasureTheory Set
open scoped ENNReal

/-- The polar interval has angular measure 2π times normalized
Haar measure on the circle. Endpoints do not contribute. -/
theorem bargmann_lintegral_angular_haar [Fact (0 < 2*Real.pi)] (f : AddCircle (2*Real.pi) → ℝ≥0∞) :
    (∫⁻ θ : ℝ in Ioo (-Real.pi) Real.pi, f (θ : AddCircle (2*Real.pi))) =
      ENNReal.ofReal (2*Real.pi) * ∫⁻ θ, f θ ∂AddCircle.haarAddCircle := by
  have E : -Real.pi+2*Real.pi = Real.pi := by ring
  have hI : Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) (-Real.pi+2*Real.pi) :=
    congrArg (Ioc (-Real.pi)) E.symm
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, hI,
    AddCircle.lintegral_preimage (2*Real.pi) (-Real.pi) f]
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := 2*Real.pi),
    lintegral_smul_measure, smul_eq_mul]

/-- At the polar angle, the first Fourier mode is the complex unit
vector in that direction. This identifies the torus integrand. -/
theorem bargmann_polar_eq_fourier (r θ : ℝ) :
    Complex.polarCoord.symm (r,θ) = (r:ℂ)*fourier 1 (θ : AddCircle (2*Real.pi)) := by
  rw [Complex.polarCoord_symm_apply,fourier_coe_apply,← Complex.exp_ofReal_mul_I]
  congr 2
  push_cast
  have H : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [H] <;> ring

#print axioms bargmann_lintegral_angular_haar
#print axioms bargmann_polar_eq_fourier

end Nuttall
