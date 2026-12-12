import Nuttall.DeficitIIFirstModeD10
import Nuttall.DeficitIILiteralMomentSplit
import Nuttall.DeficitIICDGaugeFredholm
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex MeasureTheory Polynomial Matrix
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Polynomial Matrix BigOperators

noncomputable section

set_option autoImplicit false

/-- A9b and B11 are the same moment matrix
    after literal first-mode transport.

    No invertibility of either matrix is assumed. -/
theorem firstMode_cdMoment_eq_B11
    (q p : ℕ) (d ε a b x₀ : ℝ)
    (χ : ℝ → ℝ)
    (hF : ∀ j : ℕ, Integrable
      (physicalMomentDensity a b χ (deriv χ)
        (Polynomial.X^j)
        (firstModeWeight q d ε)))
    (hTransport : ∀ j : ℕ,
      (∫ y, firstModeMonomialDensity
        q j a b d ε χ y) =
        (2*(Real.pi:ℂ)*I) *
          normalizedStraightMoment
            (firstModeWeight q d ε) x₀ j) :
    cdMoment
      (tempoFirstModeGeometryFunctional
        q d ε a b χ (deriv χ) hF) p =
      firstModeMomentMatrix q p d ε x₀ := by

  have hDensity (j : ℕ) :
      physicalMomentDensity a b χ (deriv χ)
        (Polynomial.X^j)
        (firstModeWeight q d ε) =
      firstModeMonomialDensity
        q j a b d ε χ := by

    funext y

    simp [physicalMomentDensity,
      firstModeMonomialDensity] <;> ring <;> exact Or.inl True.intro

  rw [tempo_firstModeGeometry_cdMoment]

  ext i j

  change
    (∫ y, physicalMomentDensity
      a b χ (deriv χ)
        (Polynomial.X^(i.val+j.val))
        (firstModeWeight q d ε) y) /
        tempoContourDen =
      normalizedStraightMoment
        (firstModeWeight q d ε) x₀
        (i.val+j.val)

  rw [hDensity,hTransport]

  unfold tempoContourDen

  field_simp [Real.pi_ne_zero,
    Complex.I_ne_zero] <;> ring

/-- Literal first column of the normalized RH
    matrix, with ranks n+1 and n.

    The functional is supplied by A9b.
    This definition asserts no orthogonality
    or determinant nonvanishing. -/
def firstModeTempoU1
    (ℓ : CDFunctional) (n q : ℕ)
    (a b u h R lam ε : ℝ)
    (χ : ℝ → ℝ) (ell w : ℂ) :
    Fin 2 → ℂ :=
  let e :=
    physicalMellinOuterExponential
      a b u h R lam ε (q:ℝ) χ ell w
  ![
    Complex.exp (-((q:ℂ)*(ell/2))) *
      (cdMonic ℓ (n+1)).eval w / e,
    Complex.exp ((q:ℂ)*(ell/2)) *
      (-(cdMonic ℓ n).eval w /
        cdNorm ℓ n) / e
  ]

/-- The actual physical normalization is the
    existing finite-Fredholm gauge. -/
theorem firstModeTempoU1_eq_cdGaugeY
    (ℓ : CDFunctional) (n q : ℕ)
    (a b u h R lam ε : ℝ)
    (χ : ℝ → ℝ) (ell w : ℂ) :
    firstModeTempoU1
      ℓ n q a b u h R lam ε χ ell w =
    cdGaugeY ℓ n
      (cdTempoLeftGauge ((q:ℂ)*(ell/2)))
      (fun z =>
        (physicalMellinOuterExponential
          a b u h R lam ε (q:ℝ) χ ell z)⁻¹)
      w := by

  funext i

  fin_cases i <;>
    simp [firstModeTempoU1,cdGaugeY,
      cdTempoLeftGauge,cdTempoY,
      Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,div_eq_mul_inv] <;> ring

/-- The determinant-one left gauge is unchanged. -/
theorem firstModeTempoU1_leftGauge_det
    (q : ℕ) (ell : ℂ) :
    (cdTempoLeftGauge
      ((q:ℂ)*(ell/2))).det = 1 :=
  cd_tempo_leftGauge_det _

/-- The two adjacent moment determinants are
    the exact hypotheses required downstream.

    This lemma does not prove either one. -/
theorem firstModeTempoU1_norm_ne_zero_of_adjacent
    (ℓ : CDFunctional) (n : ℕ)
    (h₀ : (cdMoment ℓ n).det ≠ 0)
    (h₁ : (cdMoment ℓ (n+1)).det ≠ 0) :
    cdNorm ℓ n ≠ 0 :=
  cd_norm_ne_zero ℓ n h₀ h₁

end
end Nuttall.DeficitII
