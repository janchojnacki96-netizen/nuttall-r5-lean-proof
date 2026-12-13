import Nuttall.DeficitIISaddleLiteralTransition
import Nuttall.DeficitIISaddlePhysicalPhaseReceipt

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology Filter

noncomputable section

/-- The exact C18 period disappears from the
full action exponential, because q*lambda=p. -/
theorem c19_action_period_exp
    (q p : ℕ)
    (e lam : ℝ)
    (φ : ℂ → ℂ)
    (w Φ : ℂ)
    (hp : (q : ℝ)*lam = (p : ℝ))
    (hPhase :
      φ w = Φ+2*(lam : ℂ)*(Real.pi : ℂ)*I) :

    Complex.exp
      ((q : ℂ)*c13Action e φ w) =

    Complex.exp
      ((q : ℂ)*
        (Φ-((2*Real.log 2*e : ℝ) : ℂ)*w)) := by

  have hpC :
      (q : ℂ)*(lam : ℂ) = (p : ℂ) := by
    exact_mod_cast hp

  have he :
      (q : ℂ)*c13Action e φ w =

      (q : ℂ)*
        (Φ-((2*Real.log 2*e : ℝ) : ℂ)*w) +

      (p : ℂ)*(2*(Real.pi : ℂ)*I) := by

    unfold c13Action

    rw [hPhase]

    linear_combination
      (2*(Real.pi : ℂ)*I)*hpC

  rw [he,Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I,
    mul_one]

/-- Exact absolute density on the actual
upper vertical of C14.

Only the zero-coordinate density identity
is used; no Gaussian integral is evaluated. -/
theorem c19_density_vertical_norm
    (q : ℕ)
    (e b x y : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ) (ell : ℂ)
    (hb : 0 ≤ b)
    (hlo : χ (-b)+e^6 ≤ x)
    (hhi : χ b+e^6 ≤ x)
    (hy : b < y) :

    let w := cartPoint x y
    let φ := c14Phase e G ell

    ‖c14GlobalDensity q e b x χ G ell y‖ =

      (‖c12Normalizer‖ *
        ‖c13Amplitude q e w 0‖) *

      Real.exp ((q : ℝ)*
        (c13Action e φ w).re) := by

  intro w φ

  have hy₀ : 0 ≤ y :=
    hb.trans hy.le

  have hyAbs : b < |y| := by
    rwa [abs_of_nonneg hy₀]

  have hpt :=
    correctionPoint_eq_vertical_outside
      hb hlo hhi hyAbs

  have ht :=
    c14_exterior_deriv_zero
      hb hlo hhi hyAbs

  have he :
      c14GlobalDensity q e b x χ G ell y =
        c13Density q e φ w 0 := by

    simp only [
      c14GlobalDensity,tempoContourDensity,
      ht,Complex.ofReal_zero,zero_add,
      hpt,c14_weight_eq,c13Density,
      c13Vertical,mul_zero,add_zero,w,φ]

  have hF :=
    c13_density_factor q e φ w 0 0

  have hF' :
      c13Density q e φ w 0 =
        (c12Normalizer *
          Complex.exp
            ((q : ℂ)*c13Action e φ w)) *
          c13Amplitude q e w 0 := by

    simpa [c13Remainder,c13Vertical,
      c12Gaussian] using hF

  rw [he,hF',norm_mul,norm_mul,
    Complex.norm_exp]

  simp [Complex.mul_re] <;> ring

end
end Nuttall.DeficitII
