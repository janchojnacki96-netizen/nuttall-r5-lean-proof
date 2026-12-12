import Nuttall.DeficitIISaddleGaussian

namespace Nuttall.DeficitII

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

def c12Window (W : ℝ) : Set ℝ :=
  Set.Icc (-W) W

def c12LocalError
    (f0 : ℂ) (η ρ : ℝ) : ℝ :=
  η + 2 * ρ * (‖f0‖ + η)

/-- Pointwise error in amplitude and exponential
Taylor remainder. -/
theorem c12_amplitude_phase_error
    (a f0 R : ℂ)
    (η ρ : ℝ)
    (hη : 0 ≤ η)
    (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1)
    (ha : ‖a - f0‖ ≤ η)
    (hR : ‖R‖ ≤ ρ) :
    ‖a * Complex.exp R - f0‖ ≤
      c12LocalError f0 η ρ := by

  have hA : ‖a‖ ≤ ‖f0‖ + η := by
    calc
      ‖a‖ = ‖(a - f0) + f0‖ := by
        congr 1
        ring
      _ ≤ ‖a - f0‖ + ‖f0‖ :=
        norm_add_le _ _
      _ ≤ _ := by linarith

  have hExp :
      ‖Complex.exp R - 1‖ ≤ 2 * ρ :=
    (Complex.norm_exp_sub_one_le
      (hR.trans hρ1)).trans
        (mul_le_mul_of_nonneg_left hR
          (by norm_num))

  rw [show a * Complex.exp R - f0 =
    (a - f0) + a * (Complex.exp R - 1)
    by ring]

  calc
    _ ≤ ‖a - f0‖ +
          ‖a * (Complex.exp R - 1)‖ :=
      norm_add_le _ _
    _ ≤ η + (‖f0‖ + η) * (2 * ρ) := by
      rw [norm_mul]
      exact add_le_add ha
        (mul_le_mul hA hExp
          (norm_nonneg _)
          (add_nonneg (norm_nonneg _) hη))
    _ = _ := by
      unfold c12LocalError
      ring

/-- The factor 1+r from the higher theta modes
is absorbed in the amplitude, without losing its
complex phase. -/
theorem c12_effective_amplitude
    (f f0 r : ℂ)
    (η τ : ℝ)
    (hη : 0 ≤ η)
    (hf : ‖f - f0‖ ≤ η)
    (hr : ‖r‖ ≤ τ) :
    ‖f * (1 + r) - f0‖ ≤
      η + (‖f0‖ + η) * τ := by

  have hF : ‖f‖ ≤ ‖f0‖ + η := by
    calc
      _ = ‖(f - f0) + f0‖ := by
        congr 1
        ring
      _ ≤ ‖f - f0‖ + ‖f0‖ :=
        norm_add_le _ _
      _ ≤ _ := by linarith

  rw [show f * (1 + r) - f0 =
    (f - f0) + f * r by ring]

  calc
    _ ≤ ‖f - f0‖ + ‖f * r‖ :=
      norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add hf
        (mul_le_mul hF hr
          (norm_nonneg _)
          (add_nonneg (norm_nonneg _) hη))

private theorem c12_far_sq
    (W s : ℝ)
    (hW : 0 ≤ W)
    (hs : s ∈ (c12Window W)ᶜ) :
    W ^ 2 ≤ s ^ 2 := by
  have h : ¬ (-W ≤ s ∧ s ≤ W) := hs
  by_cases hleft : -W ≤ s
  · have hright : ¬ s ≤ W :=
      fun hh => h ⟨hleft, hh⟩
    exact pow_le_pow_left₀ hW
      (lt_of_not_ge hright).le 2
  · have hneg : W ≤ -s := by
      linarith [lt_of_not_ge hleft]
    have H :=
      pow_le_pow_left₀ hW hneg 2
    simpa only [neg_sq] using H

/-- Exponentially small Gaussian tail.
No approximation to the complex Gaussian integral
is used in the main term. -/
theorem c12_gaussian_tail
    (b : ℂ)
    (hb : 0 < b.re)
    (W : ℝ)
    (hW : 0 ≤ W) :
    ‖∫ s in (c12Window W)ᶜ,
      c12Gaussian b s‖ ≤
      Real.exp (-b.re * W ^ 2 / 2) *
        Real.sqrt (Real.pi / (b.re / 2)) := by

  let T := (c12Window W)ᶜ
  let e := Real.exp (-b.re * W ^ 2 / 2)

  have hT : MeasurableSet T :=
    measurableSet_Icc.compl

  have hh : 0 < b.re / 2 := by linarith

  have hG :=
    integrable_exp_neg_mul_sq hb

  have hGh :=
    integrable_exp_neg_mul_sq hh

  have hMajor : Integrable
      (fun s : ℝ =>
        e * Real.exp (-(b.re / 2) * s ^ 2)) :=
    hGh.const_mul e

  have hpoint (s : ℝ) (hs : s ∈ T) :
      Real.exp (-b.re * s ^ 2) ≤
        e * Real.exp (-(b.re / 2) * s ^ 2) := by
    dsimp [e]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have H :=
      mul_le_mul_of_nonneg_left
        (c12_far_sq W s hW hs) hb.le
    nlinarith only [H]

  calc
    _ ≤ ∫ s in T, ‖c12Gaussian b s‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ s in T,
          Real.exp (-b.re * s ^ 2) := by
      simp_rw [c12_gaussian_norm]
    _ ≤ ∫ s in T,
          e * Real.exp (-(b.re / 2) * s ^ 2) :=
      setIntegral_mono_on
        hG.integrableOn hMajor.integrableOn
        hT hpoint
    _ ≤ ∫ s : ℝ,
          e * Real.exp (-(b.re / 2) * s ^ 2) :=
      setIntegral_le_integral hMajor
        (Filter.Eventually.of_forall
          (fun s =>
            mul_nonneg (Real.exp_pos _).le
              (Real.exp_pos _).le))
    _ = _ := by
      rw [integral_const_mul, integral_gaussian]

/-- Integrate the actual local amplitude and phase
error on a finite real window, then restore the
whole-line complex Gaussian. -/
theorem c12_window_vs_full
    (b : ℂ)
    (hb : 0 < b.re)
    (W : ℝ)
    (hW : 0 ≤ W)
    (a R : ℝ → ℂ)
    (f0 : ℂ)
    (η ρ : ℝ)
    (hη : 0 ≤ η)
    (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1)
    (hA : ∀ s ∈ c12Window W,
      ‖a s - f0‖ ≤ η)
    (hR : ∀ s ∈ c12Window W,
      ‖R s‖ ≤ ρ)
    (hI : IntegrableOn
      (fun s => a s * Complex.exp (R s) *
        c12Gaussian b s)
      (c12Window W) volume) :
    ‖(∫ s in c12Window W,
        a s * Complex.exp (R s) *
          c12Gaussian b s) -
      f0 * (∫ s : ℝ, c12Gaussian b s)‖ ≤
      c12LocalError f0 η ρ *
        Real.sqrt (Real.pi / b.re) +
      ‖f0‖ * Real.exp (-b.re * W ^ 2 / 2) *
        Real.sqrt (Real.pi / (b.re / 2)) := by

  let S := c12Window W
  let F : ℝ → ℂ := fun s =>
    a s * Complex.exp (R s) *
      c12Gaussian b s
  let E := c12LocalError f0 η ρ

  have hS : MeasurableSet S :=
    measurableSet_Icc

  have hE : 0 ≤ E := by
    dsimp [E, c12LocalError]
    positivity

  have hg := c12_gaussian_integrable b hb

  have hg0 : Integrable
      (fun s : ℝ => f0 * c12Gaussian b s) :=
    hg.const_mul f0

  have hd : Integrable
      (fun s : ℝ => F s -
        f0 * c12Gaussian b s)
      (volume.restrict S) :=
    hI.sub' hg0.integrableOn

  have hMaj : Integrable
      (fun s : ℝ =>
        E * Real.exp (-b.re * s ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul E

  have hpoint (s : ℝ) (hs : s ∈ S) :
      ‖F s - f0 * c12Gaussian b s‖ ≤
        E * Real.exp (-b.re * s ^ 2) := by
    dsimp [F]
    rw [← sub_mul, norm_mul,
      c12_gaussian_norm]
    exact mul_le_mul_of_nonneg_right
      (c12_amplitude_phase_error
        (a s) f0 (R s)
        η ρ hη hρ hρ1
        (hA s hs) (hR s hs))
      (Real.exp_pos _).le

  have hlocal :
      ‖(∫ s in S, F s) -
        f0 * (∫ s in S, c12Gaussian b s)‖ ≤
        E * Real.sqrt (Real.pi / b.re) := by
    calc
      _ = ‖∫ s in S,
            F s - f0 * c12Gaussian b s‖ := by
        rw [integral_sub hI hg0.integrableOn,
          integral_const_mul]
      _ ≤ ∫ s in S,
            ‖F s - f0 * c12Gaussian b s‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ s in S,
            E * Real.exp (-b.re * s ^ 2) :=
        setIntegral_mono_on
          hd.norm hMaj.integrableOn
          hS hpoint
      _ ≤ ∫ s : ℝ,
            E * Real.exp (-b.re * s ^ 2) :=
        setIntegral_le_integral hMaj
          (Filter.Eventually.of_forall
            (fun s =>
              mul_nonneg hE
                (Real.exp_pos _).le))
      _ = _ := by
        rw [integral_const_mul, integral_gaussian]

  have htail :=
    c12_gaussian_tail b hb W hW

  have hsplit :=
    integral_add_compl hS hg

  change
    ‖(∫ s in S, F s) -
      f0 * (∫ s : ℝ, c12Gaussian b s)‖ ≤ _

  rw [← hsplit]

  rw [show
    (∫ s in S, F s) -
        f0 * ((∫ s in S, c12Gaussian b s) +
          (∫ s in Sᶜ, c12Gaussian b s)) =
      ((∫ s in S, F s) -
        f0 * (∫ s in S, c12Gaussian b s)) -
        f0 * (∫ s in Sᶜ, c12Gaussian b s)
    by ring]

  calc
    _ ≤
        ‖(∫ s in S, F s) -
          f0 * (∫ s in S, c12Gaussian b s)‖ +
        ‖f0 * (∫ s in Sᶜ, c12Gaussian b s)‖ :=
      norm_sub_le _ _
    _ ≤
        E * Real.sqrt (Real.pi / b.re) +
        ‖f0‖ *
          (Real.exp (-b.re * W ^ 2 / 2) *
            Real.sqrt (Real.pi / (b.re / 2))) := by
      rw [norm_mul]
      exact add_le_add hlocal
        (mul_le_mul_of_nonneg_left
          htail (norm_nonneg _))
    _ = _ := by
      dsimp [E]
      ring

def c12FactoredMass
    (b amp : ℂ)
    (a R : ℝ → ℂ)
    (W : ℝ) : ℂ :=
  c12Normalizer * amp *
    (∫ s in c12Window W,
      a s * Complex.exp (R s) *
        c12Gaussian b s)

def c12ModelMass
    (b amp f0 : ℂ) : ℂ :=
  f0 * amp *
    (c12Half
      ((8 : ℂ) * (Real.pi : ℂ) * b))⁻¹

/-- Complete local Gaussian approximation
including the normalization and complex phase. -/
theorem c12_saddle_error
    (b amp f0 : ℂ)
    (hb : 0 < b.re)
    (W : ℝ)
    (hW : 0 ≤ W)
    (a R : ℝ → ℂ)
    (η ρ : ℝ)
    (hη : 0 ≤ η)
    (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1)
    (hA : ∀ s ∈ c12Window W,
      ‖a s - f0‖ ≤ η)
    (hR : ∀ s ∈ c12Window W,
      ‖R s‖ ≤ ρ)
    (hI : IntegrableOn
      (fun s => a s * Complex.exp (R s) *
        c12Gaussian b s)
      (c12Window W) volume) :
    ‖c12FactoredMass b amp a R W -
      c12ModelMass b amp f0‖ ≤
      ‖c12Normalizer‖ * ‖amp‖ *
        (c12LocalError f0 η ρ *
          Real.sqrt (Real.pi / b.re) +
         ‖f0‖ * Real.exp (-b.re * W ^ 2 / 2) *
          Real.sqrt (Real.pi / (b.re / 2))) := by

  have H :=
    c12_window_vs_full
      b hb W hW a R f0 η ρ
      hη hρ hρ1 hA hR hI

  have he :
      c12ModelMass b amp f0 =
        (c12Normalizer * amp) *
          (f0 * (∫ s : ℝ, c12Gaussian b s)) := by
    unfold c12ModelMass
    rw [← c12_gaussian_normalized b hb]
    ring

  rw [c12FactoredMass, he, ← mul_sub,
    norm_mul, norm_mul]

  exact mul_le_mul_of_nonneg_left H
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end

end Nuttall.DeficitII
