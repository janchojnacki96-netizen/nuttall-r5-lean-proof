import Nuttall.DeficitIILiteralMixedKernel
import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitICauchyRayUniformFarField
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Polynomial Matrix MeasureTheory Set
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph

open scoped Polynomial Matrix BigOperators
open scoped ComplexConjugate

noncomputable section

/-- Both polynomials of ONE rank-(n+1) CD problem.

    The lower polynomial retains the actual
    negative CD normalization. -/
def c81CDPolynomial
    (ℓ : CDFunctional) (n : ℕ)
    (i : Fin 2) : Polynomial ℂ :=
  if i = 0 then cdMonic ℓ (n+1)
  else
    Polynomial.C (-(cdNorm ℓ n)⁻¹) *
      cdMonic ℓ n

/-- Common coefficient space, including the
    leading monic coefficient.

    The lower polynomial is zero-padded. -/
def c81CDCoeff
    (ℓ : CDFunctional) (n : ℕ)
    (i : Fin 2) : Fin (n+2) → ℂ :=
  fun k => (c81CDPolynomial ℓ n i).coeff k.val

theorem c81_kernelPolynomial_eq
    (ℓ : CDFunctional) (n : ℕ)
    (i : Fin 2) :

    kernelPolynomial (c81CDCoeff ℓ n i) =
      c81CDPolynomial ℓ n i := by

  apply Polynomial.ext
  intro k

  by_cases hk : k < n+2

  · exact kernelPolynomial_coeff
      (c81CDCoeff ℓ n i) ⟨k,hk⟩

  · have hdeg :=
      kernelPolynomial_natDegree_le
        (c81CDCoeff ℓ n i)

    have hlt :
        (kernelPolynomial
          (c81CDCoeff ℓ n i)).natDegree < k := by
      omega

    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      hlt]

    by_cases hi : i = 0

    · simp [c81CDPolynomial,hi,
        cd_monic_coeff_above ℓ
          (show n+1 < k by omega)]

    · simp [c81CDPolynomial,hi,
        Polynomial.coeff_C_mul,
        cd_monic_coeff_above ℓ
          (show n < k by omega)]

/-- The actual CD column, including its sign
    and original lower normalization. -/
theorem c81_cdPolynomial_eval
    (ℓ : CDFunctional) (n : ℕ)
    (i : Fin 2) (w : ℂ) :

    (c81CDPolynomial ℓ n i).eval w =
      cdTempoY ℓ n w i := by

  by_cases hi : i = 0 <;>
    simp [c81CDPolynomial,cdTempoY,hi,
      div_eq_mul_inv] <;> ring

/-- Transfer arbitrary polynomial moments to
    the existing literal first-mode source.

    Exactly one factor 1/(2πi).
    No nonsingularity is required here. -/
theorem c81_literal_source_moment
    (q : ℕ) (d e a b : ℝ)
    (χ : ℝ → ℝ)

    (hI : ∀ j : ℕ,
      Integrable
        (firstModeMonomialDensity q j a b d e χ))

    {m : ℕ} (c : Fin m → ℂ)
    (j : ℕ) :

    let ℓ := tempoD10Functional q d e a b χ hI
    let γ := physicalMomentPoint a b χ
    let g := firstModeSourceDensity q m a b d e χ c

    Integrable (fun y => (γ y)^j*g y) ∧

    (∫ y, (γ y)^j*g y)/tempoContourDen =
      ℓ (X^j * kernelPolynomial c) := by

  intro ℓ γ g

  have hSum :
      (fun y => (γ y)^j*g y) =
        (fun y => ∑ k : Fin m,
          c k *
            firstModeMonomialDensity
              q (j+k.val) a b d e χ y) := by

    funext y

    dsimp only [γ,g,firstModeSourceDensity,
      physicalMomentDensity,
      firstModeMonomialDensity]

    rw [kernelPolynomial_eval]

    simp only [Finset.mul_sum,Finset.sum_mul]

    apply Finset.sum_congr rfl
    intro k _

    rw [pow_add]
    ring

  constructor

  · rw [hSum]

    exact integrable_finsetSum _
      (fun k _ =>
        (hI (j+k.val)).const_mul (c k))

  · have H :=
      tempo_contourFunctional_eq_physicalDensity
        a b χ (deriv χ)
        (firstModeWeight q d e)
        (tempo_d10F_integrable q d e a b χ hI)
        (X^j*kernelPolynomial c)

    change
      ℓ (X^j*kernelPolynomial c) = _ at H

    have hDensity :
        physicalMomentDensity
          a b χ (deriv χ)
          (X^j*kernelPolynomial c)
          (firstModeWeight q d e) =
        fun y => (γ y)^j*g y := by

      funext y

      simp only [γ,g,firstModeSourceDensity,
        physicalMomentDensity,
        Polynomial.eval_mul,
        Polynomial.eval_X_pow]

      ring

    rw [hDensity] at H

    exact H.symm

/-- Actual upper and lower CD source moments.

    Nonsingularity is required ONLY for the
    two explicitly specified base matrices.

    The lower source is inhomogeneous at
    order n, not at order n+1. -/
theorem c81_actual_cd_source_moments
    (q n : ℕ)
    (d e a b x₀ : ℝ)
    (χ : ℝ → ℝ)

    (hI : ∀ j : ℕ,
      Integrable
        (firstModeMonomialDensity q j a b d e χ))

    -- Existing literal D10 transport.
    (hTransport : ∀ j : ℕ,
      (∫ y, firstModeMonomialDensity
        q j a b d e χ y) =
        (2*(Real.pi:ℂ)*I) *
          normalizedStraightMoment
            (firstModeWeight q d e) x₀ j)

    (h0 : (firstModeMomentMatrix
      q n d e x₀).det ≠ 0)

    (h1 : (firstModeMomentMatrix
      q (n+1) d e x₀).det ≠ 0) :

    let ℓ := tempoD10Functional q d e a b χ hI
    let γ := physicalMomentPoint a b χ

    let g (i : Fin 2) :=
      firstModeSourceDensity
        q (n+2) a b d e χ
        (c81CDCoeff ℓ n i)

    let M (i : Fin 2) (j : ℕ) :=
      (∫ y, (γ y)^j*g i y)/tempoContourDen

    (∀ i j,
      Integrable (fun y => (γ y)^j*g i y)) ∧

    (∀ j < n+1, M 0 j = 0) ∧

    (∀ j < n, M 1 j = 0) ∧

    M 1 n = -1 ∧

    M 0 (n+1) = cdNorm ℓ (n+1) := by

  intro ℓ γ g M

  have hBase (r : ℕ) :
      cdMoment ℓ r =
        firstModeMomentMatrix q r d e x₀ := by

    dsimp only [ℓ,tempoD10Functional]

    rw [tempo_cdMoment_eq_contour]

    ext i j

    exact tempo_d10F_moment_eq
      q (i.val+j.val) d e a b x₀ χ
      (hTransport (i.val+j.val))

  have h0' : (cdMoment ℓ n).det ≠ 0 := by
    rw [hBase n]
    exact h0

  have h1' : (cdMoment ℓ (n+1)).det ≠ 0 := by
    rw [hBase (n+1)]
    exact h1

  have hn : cdNorm ℓ n ≠ 0 :=
    cd_norm_ne_zero ℓ n h0' h1'

  have hReceipt (i : Fin 2) (j : ℕ) :=
    c81_literal_source_moment
      q d e a b χ hI
      (c81CDCoeff ℓ n i) j

  have hM (i : Fin 2) (j : ℕ) :
      M i j =
        ℓ (X^j*c81CDPolynomial ℓ n i) := by

    rw [← c81_kernelPolynomial_eq ℓ n i]

    exact (hReceipt i j).2

  refine ⟨fun i j => (hReceipt i j).1,
    ?_,?_,?_,?_⟩

  · intro j hj

    rw [hM]

    simp only [c81CDPolynomial,if_pos rfl]

    exact cd_monic_orthogonal
      ℓ (n+1) h1' ⟨j,hj⟩

  · intro j hj

    rw [hM]

    simp only [c81CDPolynomial,
      if_neg (by decide : (1:Fin 2) ≠ 0)]

    rw [cd_pair_C,
      cd_monic_orthogonal ℓ n h0' ⟨j,hj⟩,
      mul_zero]

  · rw [hM]

    simp only [c81CDPolynomial,
      if_neg (by decide : (1:Fin 2) ≠ 0)]

    rw [cd_pair_C,
      mul_comm (X^n) (cdMonic ℓ n),
      ← cd_norm_eq_last_moment ℓ n h0']

    field_simp [hn] <;> ring

  · rw [hM]

    change ℓ (X^(n+1) * cdMonic ℓ (n+1)) = cdNorm ℓ (n+1)

    rw [mul_comm (X^(n+1))
        (cdMonic ℓ (n+1)),
      ← cd_norm_eq_last_moment ℓ (n+1) h1']

/-- Both rows use the SAME rank-(n+1)
    physical phase and the SAME calibrated level.

    The coefficient count n+2 is not the
    physical phase rank. -/
def c81NormalizedCDRow
    (q n : ℕ)
    {e : ℝ}
    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ)
    (ℓ : CDFunctional)
    (i : Fin 2)
    (w : ℂ) : D8Row :=

  let lam := ((n+1:ℕ):ℝ)/(q:ℝ)

  let ell := calibratedMellinLevel
    S.a S.u S.h S.R lam e

  let U :=
    firstModeNormalizedRow
      q (n+2) S.a S.b S.u S.h S.R
      lam (4*(q:ℝ)*e) e χ
      (c81CDCoeff ℓ n i) ell w

  let l :=
    cdTempoLeftGauge ((q:ℂ)*ell/2) i i

  WithLp.toLp 2 ![l*U.1,l*U.2]

/-- EXACT first column of the normalized
    inhomogeneous two-row construction.

    This holds at every point, hence at both
    ORIGINAL conjugate saddle nodes.

    No moment determinant assumption occurs
    in this algebraic gauge identity. -/
theorem c81_normalized_first_column_eq
    (q n : ℕ)
    {e : ℝ}
    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ)
    (ℓ : CDFunctional)
    (w : ℂ) :

    let lam := ((n+1:ℕ):ℝ)/(q:ℝ)

    let ell := calibratedMellinLevel
      S.a S.u S.h S.R lam e

    let s := tempoPhaseScalar q
      (c18LiteralG
        S.a S.b S.u S.h S.R lam e χ)
      ell

    (fun i : Fin 2 =>
      (c81NormalizedCDRow
        q n S χ ℓ i w).ofLp 0)

    = cdGaugeY ℓ n
        (cdTempoLeftGauge ((q:ℂ)*ell/2)) s w := by

  intro lam ell s

  let E := physicalMellinOuterExponential
    S.a S.b S.u S.h S.R lam e (q:ℝ)
    χ ell w

  have hInv : E⁻¹ = s w := by

    unfold E s physicalMellinOuterExponential
      tempoPhaseScalar c18LiteralG rootSheet

    rw [← Complex.exp_neg]

    push_cast <;> ring_nf

  funext i

  change
    cdTempoLeftGauge ((q:ℂ)*ell/2) i i *
      ((kernelPolynomial
        (c81CDCoeff ℓ n i)).eval w/E) =
      s w*
        ((cdTempoLeftGauge ((q:ℂ)*ell/2)
          *ᵥ cdTempoY ℓ n w) i)

  rw [c81_kernelPolynomial_eq,c81_cdPolynomial_eval,← hInv]
  simp only [div_eq_mul_inv]

  simp only [Matrix.mulVec,dotProduct,
    Fin.sum_univ_two]

  fin_cases i <;>
    simp [cdTempoLeftGauge] <;> ring

end
end Nuttall.DeficitII
