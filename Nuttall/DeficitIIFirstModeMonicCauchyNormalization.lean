import Nuttall.DeficitIIFirstModeMonicCDRows
import Nuttall.DeficitIIFirstModeD7FarField
import Nuttall.DeficitICauchyRayUniformFarField
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.TruncatedDeformation

open scoped Matrix Polynomial BigOperators

noncomputable section

private theorem c82_den_ne_zero :
    tempoContourDen ≠ 0 := by
  unfold tempoContourDen
  exact mul_ne_zero
    (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem c82_scale_eq_inv :
    cauchyArcCauchyScale 1 = tempoContourDen⁻¹ := by
  simp [cauchyArcCauchyScale,tempoContourDen,
    Complex.ofReal_mul,one_div]

/-- Exact inhomogeneous extension of the
    existing D7 zero-moment identity.

    The normalized last moment is -1.
    No moment matrix or inverse is introduced. -/
theorem c82_transform_with_last_moment
    (γ g : ℝ → ℂ)
    (n : ℕ)
    (w : ℂ)
    (hw : w ≠ 0)

    (hgap : ∀ᵐ t ∂volume,
      γ t-w ≠ 0)

    (hI : ∀ j : ℕ,
      Integrable (fun t => (γ t)^j*g t))

    (hRow : ∀ j ≤ n+1,
      Integrable
        (fun t => (γ t)^j*g t/(γ t-w)))

    (hZero : ∀ j < n,
      (∫ t, (γ t)^j*g t)/tempoContourDen = 0)

    (hLast :
      (∫ t, (γ t)^n*g t)/tempoContourDen = -1) :

    cauchyArcCauchyScale 1 *
      cauchySourceTransform volume γ g w

    =

    (1+cauchyArcCauchyScale 1 *
      cauchySourceTransform volume γ
        (fun t => (γ t)^(n+1)*g t) w) /
          w^(n+1) := by

  let gn (t : ℝ) := (γ t)^n*g t

  let gp (t : ℝ) := (γ t)^(n+1)*g t

  have hZeroRaw (j : ℕ) (hj : j < n) :
      (∫ t, (γ t)^j*g t) = 0 := by

    simpa only [zero_mul] using
      (div_eq_iff c82_den_ne_zero).mp
        (hZero j hj)

  have hLastRaw :
      (∫ t, gn t) = -tempoContourDen := by

    simpa only [gn,neg_one_mul] using
      (div_eq_iff c82_den_ne_zero).mp hLast

  -- Reuse D7 through exactly n zero moments.
  have hCancel :

      cauchySourceTransform volume γ g w =
        cauchySourceTransform volume γ gn w /
          w^n :=

    cauchySourceTransform_eq_div_pow_of_zero_moments
      (p := n) hw hgap

      (fun j hj => hRow j (by omega))

      (fun j hj => ⟨hI j,hZeroRaw j hj⟩)

  -- The next moment is NOT zero.
  have hStep :

      cauchySourceTransform volume γ gp w =

        (∫ t, gn t) +
          w*cauchySourceTransform volume γ gn w := by

    unfold cauchySourceTransform

    rw [← integral_const_mul,
      ← integral_add
        (hI n)
        ((hRow n (by omega)).const_mul w)]

    apply integral_congr_ae

    filter_upwards [hgap] with t ht

    dsimp only [gp,gn]

    rw [pow_succ]

    field_simp [ht] <;> ring

  have hPower :

      w^n*cauchySourceTransform volume γ g w =
        cauchySourceTransform volume γ gn w := by

    rw [hCancel,
      mul_comm (w^n),
      div_mul_cancel₀ _ (pow_ne_zero n hw)]

  have hPower' :

      w^(n+1)*
        cauchySourceTransform volume γ g w =
          w*cauchySourceTransform volume γ gn w := by

    rw [pow_succ]

    calc
      _ = w*(w^n*
            cauchySourceTransform volume γ g w) :=
        by ring

      _ = _ := by rw [hPower]

  have hScale :
      cauchyArcCauchyScale 1 *
        tempoContourDen = 1 := by

    rw [c82_scale_eq_inv,
      inv_mul_cancel₀ c82_den_ne_zero]

  apply (eq_div_iff
    (pow_ne_zero (n+1) hw)).2

  calc
    _ = cauchyArcCauchyScale 1 *
          (w^(n+1)*
            cauchySourceTransform volume γ g w) :=
      by ring

    _ = cauchyArcCauchyScale 1 *
          (w*cauchySourceTransform volume γ gn w) :=
      by rw [hPower']

    _ = cauchyArcCauchyScale 1 *
          (cauchySourceTransform volume γ gp w+
            tempoContourDen) := by

      rw [hStep,hLastRaw]
      ring

    _ = _ := by
      rw [mul_add,hScale,add_comm]

/-- C82: both actual CD rows, with the same
    rank-(n+1) phase and C81 normalization.

    Exact formulas for the second column.
    The lower row retains its unit term. -/
theorem c82_actual_cd_second_column
    (q n : ℕ)
    {e : ℝ}

    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))

    (χ : ℝ → ℝ)
    (x₀ : ℝ)

    (hχ : ContinuousOn χ (Icc (-S.b) S.b))

    (hends : χ (-S.b)=S.a ∧ χ S.b=S.a)

    (hI : ∀ j : ℕ,
      Integrable
        (firstModeMonomialDensity
          q j S.a S.b
          (4*(q:ℝ)*e) e χ))

    (hTransport : ∀ j : ℕ,
      (∫ y, firstModeMonomialDensity
        q j S.a S.b
        (4*(q:ℝ)*e) e χ y) =

        (2*(Real.pi:ℂ)*I) *
          normalizedStraightMoment
            (firstModeWeight
              q (4*(q:ℝ)*e) e) x₀ j)

    -- Only the local C81 inputs.
    (h0 : (firstModeMomentMatrix
      q n (4*(q:ℝ)*e) e x₀).det ≠ 0)

    (h1 : (firstModeMomentMatrix
      q (n+1) (4*(q:ℝ)*e) e x₀).det ≠ 0) :

    let d := 4*(q:ℝ)*e

    let lam := ((n+1:ℕ):ℝ)/(q:ℝ)

    let ell := calibratedMellinLevel
      S.a S.u S.h S.R lam e

    let ℓ := tempoD10Functional
      q d e S.a S.b χ hI

    let γ := physicalMomentPoint S.a S.b χ

    let g (i : Fin 2) :=
      firstModeSourceDensity
        q (n+2) S.a S.b d e χ
        (c81CDCoeff ℓ n i)

    let E (w : ℂ) :=
      physicalMellinOuterExponential
        S.a S.b S.u S.h S.R
        lam e (q:ℝ) χ ell w

    let Y (i : Fin 2) (w : ℂ) :=
      firstModeY₂
        q (n+2) S.a S.b d e χ
        (c81CDCoeff ℓ n i) w

    let Rem (i : Fin 2) (w : ℂ) :=
      cauchyArcCauchyScale 1 *
        cauchySourceTransform volume γ
          (fun t => (γ t)^(n+1)*g i t) w

    ∀ w : ℂ,
      w ≠ 0 →
      w ∉ range γ →

      Y 0 w = Rem 0 w/w^(n+1) ∧

      Y 1 w = (1+Rem 1 w)/w^(n+1) ∧

      (c81NormalizedCDRow
        q n S χ ℓ 0 w).ofLp 1 =

        Complex.exp (-((q:ℂ)*ell/2)) *
          (E w/w^(n+1))*Rem 0 w ∧

      (c81NormalizedCDRow
        q n S χ ℓ 1 w).ofLp 1 =

        Complex.exp ((q:ℂ)*ell/2) *
          (E w/w^(n+1))*(1+Rem 1 w) := by

  intro d lam ell ℓ γ g E Y Rem w hw hoff

  obtain ⟨hInt,hUp,hLow,hLast,_⟩ :=
    c81_actual_cd_source_moments
      q n d e S.a S.b x₀ χ
      hI hTransport h0 h1

  have hgap : ∀ᵐ t ∂volume,
      γ t-w ≠ 0 :=

    ae_of_all _ (fun t ht =>
      hoff ⟨t,sub_eq_zero.mp ht⟩)

  -- All weighted denominator integrals
  -- follow from actual source integrability.
  have hRow (i : Fin 2) (j : ℕ) :

      Integrable
        (fun t => (γ t)^j*g i t/(γ t-w)) :=

    integrable_physicalMoment_div_of_off_source
      hχ hends (hInt i j) hoff

  have hUpperZero (j : ℕ) (hj : j < n+1) :

      (∫ t, (γ t)^j*g 0 t) = 0 := by

    simpa only [zero_mul] using
      (div_eq_iff c82_den_ne_zero).mp
        (hUp j hj)

  -- Upper row: ordinary D7 cancellation
  -- through the common physical rank p.
  have hY₀ :
      Y 0 w = Rem 0 w/w^(n+1) := by

    change
      cauchyArcCauchyScale 1 *
        cauchySourceTransform volume γ (g 0) w =
          Rem 0 w/w^(n+1)

    rw [cauchySourceTransform_eq_div_pow_of_zero_moments
      (p := n+1) hw hgap

      (fun j _ => hRow 0 j)

      (fun j hj =>
        ⟨hInt 0 j,hUpperZero j hj⟩)]

    unfold Rem
    ring

  -- Lower row: exact inhomogeneous term.
  have hY₁ :
      Y 1 w = (1+Rem 1 w)/w^(n+1) := by

    exact c82_transform_with_last_moment
      γ (g 1) n w hw hgap

      (hInt 1)

      (fun j _ => hRow 1 j)

      hLow hLast

  refine ⟨hY₀,hY₁,?_,?_⟩

  · change
      cdTempoLeftGauge
        ((q:ℂ)*ell/2) 0 0 *
          (Y 0 w*E w) = _

    rw [hY₀]

    simp [cdTempoLeftGauge,div_eq_mul_inv] <;>
      ring

  · change
      cdTempoLeftGauge
        ((q:ℂ)*ell/2) 1 1 *
          (Y 1 w*E w) = _

    rw [hY₁]

    simp [cdTempoLeftGauge,div_eq_mul_inv] <;>
      ring

end
end Nuttall.DeficitII
