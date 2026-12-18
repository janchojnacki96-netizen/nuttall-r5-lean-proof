import Nuttall.DeficitIISaddleGaussianError
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Nuttall.DeficitII

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

def c12Vertical (z : ℂ) (s : ℝ) : ℂ :=
  z + Complex.I * (s : ℂ)

/-- Upward vertical parametrization has derivative i. -/
theorem c12_vertical_deriv
    (z : ℂ) (s : ℝ) :
    HasDerivAt (c12Vertical z) Complex.I s := by
  have hF :
      HasFDerivAt
        (fun x : ℝ => (x : ℂ))
        Complex.ofRealCLM s :=
    Complex.ofRealCLM.hasFDerivAt

  have h :
      HasDerivAt
        (fun x : ℝ => (x : ℂ))
        (1 : ℂ) s := by
    simpa using hF.hasDerivAt

  have hi : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I s := by
    simpa only [mul_one] using h.const_mul Complex.I
  exact hi.const_add z

/-- Exact differential factor on the upward segment. -/
theorem c12_vertical_jacobian :
    Complex.I /
      (2 * (Real.pi : ℂ) * Complex.I) =
      (((2 * Real.pi : ℝ) : ℂ))⁻¹ := by
  have hp : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hp, Complex.I_ne_zero] <;> ring

theorem c12_jacobian_theta :
    (Complex.I /
      (2 * (Real.pi : ℂ) * Complex.I)) *
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      c12Normalizer := by
  rw [c12_vertical_jacobian]
  unfold c12Normalizer

  have hp : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero

  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast
      (Real.sqrt_pos.2
        (by norm_num : (0 : ℝ) < 2)).ne'

  push_cast
  field_simp [hp, hs] <;> ring

def c12Phase
    (φ : ℂ → ℂ) (ell : ℝ)
    (z : ℂ) : ℂ :=
  φ z - (ell : ℂ) * z

def c12Remainder
    (q : ℝ)
    (S : ℂ → ℂ)
    (z b : ℂ)
    (s : ℝ) : ℂ :=
  (q : ℂ) *
    (S (c12Vertical z s) - S z) +
      b * (s : ℂ) ^ 2

/-- Exact phase factorization; Taylor estimates enter
only later as bounds on c12Remainder. -/
theorem c12_phase_factor
    (q : ℝ)
    (S : ℂ → ℂ)
    (z b : ℂ)
    (s : ℝ) :
    Complex.exp
        ((q : ℂ) * S (c12Vertical z s)) =
      Complex.exp ((q : ℂ) * S z) *
        Complex.exp (c12Remainder q S z b s) *
          c12Gaussian b s := by
  unfold c12Remainder c12Gaussian
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

def c12OriginalWeight
    (q : ℝ)
    (f φ J : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  f z * Complex.exp ((q : ℂ) * φ z) * J z

def c12RawDensity
    (q : ℝ)
    (f φ J : ℂ → ℂ)
    (z : ℂ)
    (s : ℝ) : ℂ :=
  (Complex.I /
    (2 * (Real.pi : ℂ) * Complex.I)) *
      c12OriginalWeight q f φ J
        (c12Vertical z s)

def c12ContourMass
    (q : ℝ)
    (f φ J : ℂ → ℂ)
    (z : ℂ)
    (W : ℝ) : ℂ :=
  ∫ s in c12Window W,
    c12RawDensity q f φ J z s

def c12Amplitude
    (f r : ℂ → ℂ)
    (z : ℂ)
    (s : ℝ) : ℂ :=
  f (c12Vertical z s) *
    (1 + r (c12Vertical z s))

/-- Exact pullback of F J dw/(2 pi i) on the
upward window, using the explicit remainder in (11).

ell is B * epsilon in Tempo. -/
theorem c12_contour_factor
    (q ell W : ℝ)
    (f φ J r : ℂ → ℂ)
    (z b : ℂ)
    (h11 : ∀ s ∈ c12Window W,
      J (c12Vertical z s) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        Complex.exp
          (-(q : ℂ) * (ell : ℂ) *
            c12Vertical z s) *
        (1 + r (c12Vertical z s))) :
    c12ContourMass q f φ J z W =
      c12FactoredMass b
        (Complex.exp
          ((q : ℂ) * c12Phase φ ell z))
        (c12Amplitude f r z)
        (c12Remainder q (c12Phase φ ell) z b)
        W := by

  unfold c12ContourMass c12FactoredMass
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs

  unfold c12RawDensity c12OriginalWeight
    c12Amplitude

  rw [h11 s hs]

  let u := c12Vertical z s

  have hExp :
      Complex.exp ((q : ℂ) * φ u) *
        Complex.exp
          (-(q : ℂ) * (ell : ℂ) * u) =
      Complex.exp
        ((q : ℂ) * c12Phase φ ell u) := by
    rw [← Complex.exp_add]
    congr 1
    unfold c12Phase
    ring

  calc
    _ =
        ((Complex.I /
          (2 * (Real.pi : ℂ) * Complex.I)) *
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
        ((f u * (1 + r u)) *
          (Complex.exp ((q : ℂ) * φ u) *
           Complex.exp
             (-(q : ℂ) * (ell : ℂ) * u))) := by
      dsimp [u]
      ring
    _ = _ := by
      rw [c12_jacobian_theta, hExp]
      dsimp [u]
      rw [c12_phase_factor]
      ring

/-- Recover precisely the denominator appearing
in equation (15). -/
theorem c12_model_at_curvature
    (q : ℝ)
    (κ amp f0 : ℂ) :
    c12ModelMass
        ((q : ℂ) * κ / 2) amp f0 =
      f0 * amp /
        c12Half
          (4 * (Real.pi : ℂ) * (q : ℂ) * κ) := by
  unfold c12ModelMass

  rw [show
      (8 : ℂ) * (Real.pi : ℂ) *
        ((q : ℂ) * κ / 2) =
      4 * (Real.pi : ℂ) * (q : ℂ) * κ
      by ring]

  rw [div_eq_mul_inv]

/-- Integrability of the factored local integrand
follows from that of the actual contour density. -/
theorem c12_factored_integrable
    (q ell W : ℝ)
    (f φ J r : ℂ → ℂ)
    (z b : ℂ)
    (h11 : ∀ s ∈ c12Window W,
      J (c12Vertical z s) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        Complex.exp
          (-(q : ℂ) * (ell : ℂ) *
            c12Vertical z s) *
        (1 + r (c12Vertical z s)))
    (hI : IntegrableOn
      (c12RawDensity q f φ J z)
      (c12Window W) volume) :
    IntegrableOn
      (fun s =>
        c12Amplitude f r z s *
        Complex.exp
          (c12Remainder q
            (c12Phase φ ell) z b s) *
        c12Gaussian b s)
      (c12Window W) volume := by

  let c :=
    c12Normalizer *
      Complex.exp
        ((q : ℂ) * c12Phase φ ell z)

  let G : ℝ → ℂ := fun s =>
    c12Amplitude f r z s *
      Complex.exp
        (c12Remainder q
          (c12Phase φ ell) z b s) *
      c12Gaussian b s

  have hn : c12Normalizer ≠ 0 := by
    unfold c12Normalizer
    apply inv_ne_zero
    have H :
        0 < 2 * Real.pi * Real.sqrt 2 := by
      positivity
    exact_mod_cast H.ne'

  have hc : c ≠ 0 :=
    mul_ne_zero hn (Complex.exp_ne_zero _)

  have he : Set.EqOn
      (c12RawDensity q f φ J z)
      (fun s => c * G s)
      (c12Window W) := by
    intro s hs
    unfold c12RawDensity c12OriginalWeight
    rw [h11 s hs]
    dsimp [c, G, c12Amplitude]

    let u := c12Vertical z s

    have hExp :
        Complex.exp ((q : ℂ) * φ u) *
          Complex.exp
            (-(q : ℂ) * (ell : ℂ) * u) =
        Complex.exp
          ((q : ℂ) * c12Phase φ ell u) := by
      rw [← Complex.exp_add]
      congr 1
      unfold c12Phase
      ring

    calc
      _ =
          ((Complex.I /
            (2 * (Real.pi : ℂ) * Complex.I)) *
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
          ((f u * (1 + r u)) *
            (Complex.exp ((q : ℂ) * φ u) *
             Complex.exp
               (-(q : ℂ) * (ell : ℂ) * u))) := by
        dsimp [u]
        ring
      _ = _ := by
        rw [c12_jacobian_theta, hExp]
        dsimp [u]
        rw [c12_phase_factor]
        ring

  have H :=
    hI.congr_fun he measurableSet_Icc

  have H' :=
    H.const_mul c⁻¹

  have heq : (fun y : ℝ => c⁻¹ * (c * G y)) = G := by
    funext y
    simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  change Integrable (fun y : ℝ => c⁻¹ * (c * G y)) (volume.restrict (c12Window W)) at H'
  rw [heq] at H'
  exact H'

end

end Nuttall.DeficitII
