import Nuttall.DeficitIISaddleLiteralAmplitude
import Nuttall.DeficitIILiteralDensityReflection
import Nuttall.DeficitIILiteralMoments
import Mathlib.Tactic

namespace Nuttall.DeficitII

open MeasureTheory
open Nuttall.DeficitI

noncomputable section

def c13Vertical (z : ℂ) (u : ℝ) : ℂ :=
  z + Complex.I * (u : ℂ)

def c13Action (ε : ℝ) (φ : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  φ z -
    ((2 * Real.log 2 * ε : ℝ) : ℂ) * z

def c13Amplitude (q : ℕ) (ε : ℝ)
    (z : ℂ) (u : ℝ) : ℂ :=
  firstModePrefactor (4 * (q : ℝ) * ε)
    (c13Vertical z u) *
    (1 + c13RelativeTail
      (4 * (q : ℝ) * ε) (c13Vertical z u))

def c13Remainder
    (q : ℕ) (ε : ℝ)
    (φ : ℂ → ℂ) (z b : ℂ)
    (u : ℝ) : ℂ :=
  (q : ℂ) *
    (c13Action ε φ (c13Vertical z u) -
      c13Action ε φ z) +
    b * (u : ℂ)^2

/-- Actual normalized Fredholm weight of §4. -/
def c13RHWeight
    (q : ℕ) (ε : ℝ)
    (φ : ℂ → ℂ) (w : ℂ) : ℂ :=
  firstModePrefactor (4 * (q : ℝ) * ε) w *
    Complex.exp ((q : ℂ) * φ w) *
    dirichletTail (4 * (q : ℝ) * ε) w

def c13Density
    (q : ℕ) (ε : ℝ)
    (φ : ℂ → ℂ) (z : ℂ) (u : ℝ) : ℂ :=
  tempoContourDensity
    (c13Vertical z)
    (fun _ => Complex.I)
    (c13RHWeight q ε φ) u

def c13Mass
    (q : ℕ) (ε : ℝ)
    (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ u in c12Window (c13Width (q : ℝ)),
    c13Density q ε φ z u

/-- Exact vertical normalization, including
the second-mode factor 1/sqrt(2). -/
theorem c13_normalizer_identity :
    (Complex.I / tempoContourDen) *
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      c12Normalizer := by

  have hp : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast
      (Real.sqrt_pos.2
        (by norm_num : (0 : ℝ) < 2)).ne'

  unfold tempoContourDen c12Normalizer
  push_cast
  field_simp [hp, hs, Complex.I_ne_zero] <;> ring

/-- No relative phase normalization is substituted
for the absolute exponential amplitude. -/
theorem c13_density_factor
    (q : ℕ) (ε : ℝ)
    (φ : ℂ → ℂ)
    (z b : ℂ) (u : ℝ) :
    c13Density q ε φ z u =
      (c12Normalizer *
        Complex.exp
          ((q : ℂ) * c13Action ε φ z)) *
      (c13Amplitude q ε z u *
        Complex.exp
          (c13Remainder q ε φ z b u) *
        c12Gaussian b u) := by

  let w := c13Vertical z u

  have he :
      Complex.exp ((q : ℂ) * φ w) *
        Complex.exp
          (-((q : ℂ) *
            ((2 * Real.log 2 * ε : ℝ) : ℂ) * w)) =
      Complex.exp
        ((q : ℂ) * c13Action ε φ w) := by
    rw [← Complex.exp_add]
    congr 1
    unfold c13Action
    ring

  have hf :
      Complex.exp
        ((q : ℂ) * c13Action ε φ w) =
      Complex.exp
        ((q : ℂ) * c13Action ε φ z) *
        Complex.exp
          (c13Remainder q ε φ z b u) *
        c12Gaussian b u := by
    unfold c13Remainder c12Gaussian
    rw [← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    dsimp [w]
    ring

  unfold c13Density tempoContourDensity
    c13RHWeight c13Amplitude

  rw [c13_second_factor]

  calc
    _ =
      ((Complex.I / tempoContourDen) *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
      ((firstModePrefactor (4 * (q : ℝ) * ε) w *
        (1 + c13RelativeTail
          (4 * (q : ℝ) * ε) w)) *
        (Complex.exp ((q : ℂ) * φ w) *
          Complex.exp
            (-((q : ℂ) *
              ((2 * Real.log 2 * ε : ℝ) : ℂ) * w)))) := by
      dsimp [w]
      ring
    _ = _ := by
      rw [c13_normalizer_identity, he, hf]
      dsimp [w]
      ring

/-- Recover the factored integrability from
integrability of the literal normalized density. -/
theorem c13_factored_integrable
    (q : ℕ) (ε : ℝ)
    (φ : ℂ → ℂ) (z b : ℂ)
    (hI : IntegrableOn
      (c13Density q ε φ z)
      (c12Window (c13Width (q : ℝ))) volume) :
    IntegrableOn
      (fun u => c13Amplitude q ε z u *
        Complex.exp
          (c13Remainder q ε φ z b u) *
        c12Gaussian b u)
      (c12Window (c13Width (q : ℝ))) volume := by

  let A : ℂ :=
    c12Normalizer *
      Complex.exp
        ((q : ℂ) * c13Action ε φ z)

  let G : ℝ → ℂ := fun u =>
    c13Amplitude q ε z u *
      Complex.exp
        (c13Remainder q ε φ z b u) *
      c12Gaussian b u

  have hN : c12Normalizer ≠ 0 := by
    unfold c12Normalizer
    apply inv_ne_zero
    have hp : 0 < 2 * Real.pi * Real.sqrt 2 :=
      by positivity
    exact_mod_cast hp.ne'

  have hA : A ≠ 0 :=
    mul_ne_zero hN (Complex.exp_ne_zero _)

  have he :
      c13Density q ε φ z =
        fun u => A * G u :=
    funext (c13_density_factor q ε φ z b)

  rw [he] at hI

  have H := hI.const_mul A⁻¹

  simpa only [← mul_assoc,
    inv_mul_cancel₀ hA, one_mul, G, MeasureTheory.IntegrableOn] using H

/-- Equation (15) before using the absolute
amplitude bound supplied by D13. -/
theorem c13_literal_mass_gaussian
    (q : ℕ) (ε : ℝ)
    (φ : ℂ → ℂ)
    (z κ : ℂ)
    (hq : 0 < q)
    (hb : 0 < ((q : ℂ) * κ / 2).re)
    (η ρ : ℝ)
    (hη : 0 ≤ η)
    (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1)
    (hAmp : ∀ u ∈
      c12Window (c13Width (q : ℝ)),
      ‖c13Amplitude q ε z u -
        z ^ (7 / 4 : ℂ)‖ ≤ η)
    (hTaylor : ∀ u ∈
      c12Window (c13Width (q : ℝ)),
      ‖c13Remainder q ε φ z
        ((q : ℂ) * κ / 2) u‖ ≤ ρ)
    (hI : IntegrableOn
      (c13Density q ε φ z)
      (c12Window (c13Width (q : ℝ))) volume) :

    let b := (q : ℂ) * κ / 2
    let W := c13Width (q : ℝ)
    let amp :=
      Complex.exp
        ((q : ℂ) * c13Action ε φ z)
    let f0 := z ^ (7 / 4 : ℂ)

    ‖c13Mass q ε φ z -
      f0 * amp /
        c12Half
          (4 * (Real.pi : ℂ) *
            (q : ℂ) * κ)‖ ≤

      ‖c12Normalizer‖ * ‖amp‖ *
        (c12LocalError f0 η ρ *
          Real.sqrt (Real.pi / b.re) +
         ‖f0‖ *
          Real.exp (-b.re * W^2 / 2) *
          Real.sqrt (Real.pi / (b.re / 2))) := by

  let b := (q : ℂ) * κ / 2
  let W := c13Width (q : ℝ)
  let amp :=
    Complex.exp
      ((q : ℂ) * c13Action ε φ z)
  let f0 := z ^ (7 / 4 : ℂ)

  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq

  have hW : 0 ≤ W :=
    (c13_width_pos hqR).le

  have hInt :=
    c13_factored_integrable q ε φ z b hI

  have H :=
    c12_saddle_error b amp f0 hb W hW
      (c13Amplitude q ε z)
      (c13Remainder q ε φ z b)
      η ρ hη hρ hρ1
      hAmp hTaylor hInt

  have hm :
      c13Mass q ε φ z =
        c12FactoredMass b amp
          (c13Amplitude q ε z)
          (c13Remainder q ε φ z b) W := by
    unfold c13Mass c12FactoredMass
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro u _
    exact c13_density_factor q ε φ z b u

  have hm0 :
      c12ModelMass b amp f0 =
        f0 * amp /
          c12Half
            (4 * (Real.pi : ℂ) *
              (q : ℂ) * κ) := by
    unfold c12ModelMass
    rw [show
      (8 : ℂ) * (Real.pi : ℂ) * b =
        4 * (Real.pi : ℂ) * (q : ℂ) * κ
      by dsimp [b]; ring,
      div_eq_mul_inv]

  rw [← hm, hm0] at H

  exact H

end
end Nuttall.DeficitII
