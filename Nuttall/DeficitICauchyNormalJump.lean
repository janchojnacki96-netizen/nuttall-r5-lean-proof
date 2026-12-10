module

public import Nuttall.DeficitICauchyNormalStrongLimit
public import Nuttall.DeficitIHilbertDirichlet
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory ContinuousLinearMap FourierTransform Filter
open scoped FourierTransform ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Exact decomposition of the boundary operator
into the half-identity and the odd part. -/
theorem cauchyNormalBoundary_split
    (p q : ℂ) :
    (cauchyNormalOperator 0 p q :
      Lp E 2 (volume : Measure ℝ) →L[ℂ]
        Lp E 2 (volume : Measure ℝ)) =
      (p / 2) •
        ContinuousLinearMap.id ℂ
          (Lp E 2 (volume : Measure ℝ)) +
        q • cauchyNormalOperator 0 0 1 := by

  apply ContinuousLinearMap.ext
  intro F

  change
    cauchyNormalOperator 0 p q F =
      (p / 2) • F +
        q • cauchyNormalOperator 0 0 1 F

  apply (Lp.fourierTransformₗᵢ ℝ E).injective

  change
    𝓕 (cauchyNormalOperator 0 p q F) =
      𝓕 ((p / 2) • F +
        q • cauchyNormalOperator 0 0 1 F)

  change (Lp.fourierTransformₗᵢ ℝ E) _ = (Lp.fourierTransformₗᵢ ℝ E) (_ + _)
  rw [map_add, map_smul, map_smul]
  change 𝓕 (cauchyNormalOperator 0 p q F) =
    (p / 2) • (𝓕 F) + q • (𝓕 (cauchyNormalOperator 0 0 1 F))

  apply Lp.ext

  filter_upwards [
    cauchyNormalOperator_zero_fourier_ae p q F,
    cauchyNormalOperator_zero_fourier_ae 0 1 F,
    Lp.coeFn_add
      ((p / 2) • (𝓕 F))
      (q • (𝓕 (cauchyNormalOperator 0 0 1 F))),
    Lp.coeFn_smul (p / 2) (𝓕 F),
    Lp.coeFn_smul q
      (𝓕 (cauchyNormalOperator 0 0 1 F))]
    with ξ hfull hodd hadd hp hq

  simp only [Pi.add_apply, Pi.smul_apply]
    at hadd hp hq

  rw [hfull, hadd, hp, hq, hodd]

  simp only [one_mul, zero_add, smul_smul]

  rw [← add_smul]

  congr 1 <;> ring

/-- The oriented odd boundary operator. -/
theorem cauchyNormalBoundary_odd_scale
    (σ : ℂ) :
    (cauchyNormalOperator 0 0 σ :
      Lp E 2 (volume : Measure ℝ) →L[ℂ]
        Lp E 2 (volume : Measure ℝ)) =
      σ • cauchyNormalOperator 0 0 1 := by

  rw [cauchyNormalBoundary_split]
  module

/-- Exact flat jump, as an equality of continuous
linear operators, with orientation retained. -/
theorem cauchyNormalBoundary_jump
    (σ : ℂ) :
    (cauchyNormalOperator 0 σ σ :
      Lp E 2 (volume : Measure ℝ) →L[ℂ]
        Lp E 2 (volume : Measure ℝ)) -
      cauchyNormalOperator 0 (-σ) σ =
        σ • ContinuousLinearMap.id ℂ
          (Lp E 2 (volume : Measure ℝ)) := by

  rw [cauchyNormalBoundary_split σ σ,
    cauchyNormalBoundary_split (-σ) σ]

  module

/-- The average of the two boundary operators is
exactly the oriented odd operator. -/
theorem cauchyNormalBoundary_average
    (σ : ℂ) :
    (1 / 2 : ℂ) •
      ((cauchyNormalOperator 0 σ σ :
        Lp E 2 (volume : Measure ℝ) →L[ℂ]
          Lp E 2 (volume : Measure ℝ)) +
        cauchyNormalOperator 0 (-σ) σ) =
      cauchyNormalOperator 0 0 σ := by

  rw [cauchyNormalBoundary_split σ σ,
    cauchyNormalBoundary_split (-σ) σ,
    cauchyNormalBoundary_odd_scale σ]

  module

/-- The exact normalization of the common truncated
Hilbert limit, with the physical variable x = s-t. -/
theorem cauchyNormal_hilbertLimitMultiplier_eq
    (σ : ℂ) (ξ : ℝ) :
    hilbertLimitMultiplier
      (-σ / (2 * (Real.pi : ℂ) * Complex.I))
      (Real.pi / 2) ξ =
        cauchyNormalSymbol 0 0 σ ξ := by

  rw [cauchyNormalSymbol_zero]

  unfold hilbertLimitMultiplier

  simp only [Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat,
    zero_add]

  have hπ : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

  field_simp [hπ, Complex.I_ne_zero] <;> ring

/-- The previously constructed joint-cutoff spectral
family converges to the same oriented odd operator
as the physical normal approach.

No new dominated-convergence argument is required. -/
theorem cauchyNormalOdd_eq_truncated_strongLimit
    (σ : ℂ)
    (F : Lp E 2 (volume : Measure ℝ)) :
    Tendsto
      (fun p =>
        l2FourierMultiplier
          (hilbertCutoffMultiplier_memLp_top
            (-σ / (2 * (Real.pi : ℂ) * Complex.I))
            p) F)
      hilbertJointCutoffFilter
      (𝓝 (cauchyNormalOperator 0 0 σ F)) := by

  let a : ℂ :=
    -σ / (2 * (Real.pi : ℂ) * Complex.I)

  obtain ⟨D, hD, _, hfreq⟩ :=
    hilbertSine_frequency_limit

  -- Identify THIS scalar witness on the same joint
  -- filter. Do not assign π/2 to an unrelated witness.
  have hDexact : D = Real.pi / 2 := by

    letI : NeBot hilbertJointCutoffFilter :=
      hilbertSine_cutoff_filter_neBot

    have h1 :
        Tendsto
          (fun p : ℝ × ℝ =>
            ∫ x in p.1..p.2, Real.sin x / x)
          hilbertJointCutoffFilter
          (𝓝 D) := by

      simpa only [one_mul,
        Real.sign_of_pos
          (zero_lt_one : (0 : ℝ) < 1)] using
        hfreq (1 : ℝ)

    exact tendsto_nhds_unique h1
      hilbertSine_joint_limit_filter_pi_div_two

  have hsame (ξ : ℝ) :
      hilbertLimitMultiplier a D ξ =
        cauchyNormalSymbol 0 0 σ ξ := by

    rw [hDexact]

    exact cauchyNormal_hilbertLimitMultiplier_eq
      σ ξ

  let hm0 :
      MemLp (cauchyNormalSymbol 0 0 σ) ⊤ volume :=
    cauchyNormalSymbol_memLp_top
      (h := 0) le_rfl 0 σ

  letI : hilbertJointCutoffFilter.IsCountablyGenerated :=
    hilbertJointCutoffFilter_countablyGenerated

  have ht :
      Tendsto
        (fun p =>
          l2FourierMultiplier
            (hilbertCutoffMultiplier_memLp_top a p) F)
        hilbertJointCutoffFilter
        (𝓝 (l2FourierMultiplier hm0 F)) := by

    refine l2FourierMultiplier_strong_tendsto
      (hilbertCutoffMultiplier_memLp_top a)
      hm0
      (M := 6 * ‖a‖)
      (by positivity)
      (Eventually.of_forall
        (hilbertCutoffMultiplier_norm_le a))
      ?_ ?_ F

    · intro ξ

      rw [← hsame ξ]

      exact hilbertLimitMultiplier_norm_le
        a hD ξ

    · intro ξ

      rw [← hsame ξ]

      have h := hfreq (2 * Real.pi * ξ)

      rw [(hilbertSine_fourier_scale ξ).1] at h

      have hc :=
        (Complex.continuous_ofReal.tendsto
          (Real.sign ξ * D)).comp h

      have hh :=
        (hc.const_mul (-(2 * Complex.I))).const_mul a

      unfold hilbertLimitMultiplier
      refine Filter.Tendsto.congr' ?_ hh

      filter_upwards [
        hilbertJointCutoffFilter_eventually_valid]
        with p hp

      simp only [hilbertCutoffMultiplier,
        if_pos hp,
        hilbertTruncated_fourier_eq hp.1 hp.2 ξ,
        Function.comp_def]

  simpa only [a, cauchyNormalOperator, max_self]
    using ht

end Nuttall.DeficitI

