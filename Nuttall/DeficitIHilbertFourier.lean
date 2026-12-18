module

public import Nuttall.DeficitIHilbertFrequency
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set
open scoped FourierTransform

@[expose] def hilbertTruncatedKernel (ε R : ℝ) : ℝ → ℂ :=
  (Icc ε R ∪ Icc (-R) (-ε)).indicator
    (fun x : ℝ => (x : ℂ)⁻¹)

theorem hilbertTruncated_support_set {ε R : ℝ}
    (hε : 0 < ε) :
    {x : ℝ | ε ≤ |x| ∧ |x| ≤ R} =
      Icc ε R ∪ Icc (-R) (-ε) := by
  ext x
  simp only [mem_setOf_eq, mem_union, mem_Icc]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exfalso; linarith [h.2]
  · rw [abs_of_neg (lt_of_not_ge hx)]
    constructor
    · intro h
      exact Or.inr
        ⟨by linarith [h.2], by linarith [h.1]⟩
    · rintro (h | h)
      · exfalso; exact hx (hε.le.trans h.1)
      · exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem hilbertInv_continuousOn {S : Set ℝ}
    (hS : ∀ x ∈ S, x ≠ 0) :
    ContinuousOn (fun x : ℝ => (x : ℂ)⁻¹) S := by
  exact Complex.continuous_ofReal.continuousOn.inv₀
    (fun x hx => by exact_mod_cast hS x hx)

/-- Genuine L¹, prior to applying the Fourier formula. -/
theorem hilbertTruncatedKernel_integrable {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) :
    Integrable (hilbertTruncatedKernel ε R) volume := by
  have hp := hilbertInv_continuousOn (S := Icc ε R)
    (fun x hx => ne_of_gt (hε.trans_le hx.1))
  have hn := hilbertInv_continuousOn (S := Icc (-R) (-ε))
    (fun x hx =>
      ne_of_lt (hx.2.trans_lt (neg_lt_zero.mpr hε)))
  rw [hilbertTruncatedKernel,
    integrable_indicator_iff
      (measurableSet_Icc.union measurableSet_Icc)]
  exact IntegrableOn.union
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hεR).mp
      (hp.intervalIntegrable_of_Icc hεR))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le
      (neg_le_neg hεR)).mp
      (hn.intervalIntegrable_of_Icc (neg_le_neg hεR)))

private def hilbertFourierIntegrand (ξ x : ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) *
    Complex.I) * (x : ℂ)⁻¹

private theorem hilbertFourierIntegrand_continuousOn
    (ξ : ℝ) {S : Set ℝ}
    (hS : ∀ x ∈ S, x ≠ 0) :
    ContinuousOn (hilbertFourierIntegrand ξ) S := by
  unfold hilbertFourierIntegrand
  exact (by fun_prop : ContinuousOn
    (fun x : ℝ =>
      Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) *
        Complex.I)) S).mul
    (hilbertInv_continuousOn hS)

/-- Opposite arguments cancel the cosine terms exactly. -/
private theorem hilbertFourierIntegrand_pair (ξ x : ℝ) :
    hilbertFourierIntegrand ξ x +
      hilbertFourierIntegrand ξ (-x) =
      -(2 * Complex.I) *
        (↑(Real.sin (2 * Real.pi * ξ * x) / x) : ℂ) := by
  have hp : -2 * Real.pi * x * ξ =
      -(2 * Real.pi * ξ * x) := by ring
  have hn : -2 * Real.pi * (-x) * ξ =
      2 * Real.pi * ξ * x := by ring
  simp only [hilbertFourierIntegrand, hn, hp,
    Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, inv_neg,
    Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

/-- Fourier transform of the actual finite-cutoff kernel. -/
theorem hilbertTruncated_fourier_eq {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (ξ : ℝ) :
    𝓕 (hilbertTruncatedKernel ε R) ξ =
      -(2 * Complex.I) *
        (↑(∫ x in ε..R,
          Real.sin (2 * Real.pi * ξ * x) / x) : ℂ) := by
  let S : Set ℝ := Icc ε R ∪ Icc (-R) (-ε)
  have hS : MeasurableSet S :=
    measurableSet_Icc.union measurableSet_Icc
  have hp := hilbertFourierIntegrand_continuousOn
    ξ (S := Icc ε R)
    (fun x hx => ne_of_gt (hε.trans_le hx.1))
  have hn := hilbertFourierIntegrand_continuousOn
    ξ (S := Icc (-R) (-ε))
    (fun x hx =>
      ne_of_lt (hx.2.trans_lt (neg_lt_zero.mpr hε)))
  have hpi : IntervalIntegrable
      (hilbertFourierIntegrand ξ) volume ε R :=
    hp.intervalIntegrable_of_Icc hεR
  have hpr : IntegrableOn
      (hilbertFourierIntegrand ξ) (Icc ε R) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      hεR).mp hpi
  have hnr : IntegrableOn
      (hilbertFourierIntegrand ξ)
      (Icc (-R) (-ε)) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      (neg_le_neg hεR)).mp
      (hn.intervalIntegrable_of_Icc (neg_le_neg hεR))
  have hd : Disjoint (Icc ε R) (Icc (-R) (-ε)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    linarith [hx.1, hy.2]
  have hflipC : ContinuousOn
      (fun x : ℝ => hilbertFourierIntegrand ξ (-x))
      (Icc ε R) :=
    hn.comp continuous_neg.continuousOn
      (fun x hx => ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩)
  have hflipI : IntervalIntegrable
      (fun x : ℝ => hilbertFourierIntegrand ξ (-x))
      volume ε R :=
    hflipC.intervalIntegrable_of_Icc hεR
  have hflip :
      (∫ x in ε..R, hilbertFourierIntegrand ξ (-x)) =
        ∫ x in -R..-ε, hilbertFourierIntegrand ξ x :=
    intervalIntegral.integral_comp_neg
      (hilbertFourierIntegrand ξ) (a := ε) (b := R)
  calc
    _ = ∫ x in S, hilbertFourierIntegrand ξ x := by
      rw [Real.fourier_real_eq_integral_exp_smul,
        ← integral_indicator hS]
      apply integral_congr_ae
      filter_upwards [] with x
      change Complex.exp
        ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I) •
          S.indicator (fun y : ℝ => (y : ℂ)⁻¹) x =
            S.indicator (hilbertFourierIntegrand ξ) x
      by_cases hx : x ∈ S <;>
        simp [hx, hilbertFourierIntegrand, smul_eq_mul]
    _ = (∫ x in ε..R, hilbertFourierIntegrand ξ x) +
          ∫ x in -R..-ε, hilbertFourierIntegrand ξ x := by
      dsimp only [S]
      rw [setIntegral_union hd measurableSet_Icc hpr hnr]
      simp only [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hεR,
        ← intervalIntegral.integral_of_le
          (neg_le_neg hεR)]
    _ = ∫ x in ε..R,
          hilbertFourierIntegrand ξ x +
          hilbertFourierIntegrand ξ (-x) := by
      rw [← hflip, intervalIntegral.integral_add hpi hflipI]
    _ = _ := by
      simp_rw [hilbertFourierIntegrand_pair]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal]

@[simp] theorem hilbertTruncated_fourier_zero {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) :
    𝓕 (hilbertTruncatedKernel ε R) (0 : ℝ) = 0 := by
  rw [hilbertTruncated_fourier_eq hε hεR]
  simp

/-- Fixed orientation factor, without convolution. -/
theorem hilbertTruncated_fourier_oriented {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (ξ : ℝ) (σ : ℂ) :
    𝓕 (fun x => σ * hilbertTruncatedKernel ε R x) ξ =
      σ * (-(2 * Complex.I) *
        (↑(∫ x in ε..R,
          Real.sin (2 * Real.pi * ξ * x) / x) : ℂ)) := by
  rw [← hilbertTruncated_fourier_eq hε hεR ξ]
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul]
  ring

/-- 1/(t-s) contributes minus the convolution kernel.
The two orientations correspond to σ = 1 or σ = -1. -/
theorem hilbertTruncated_cauchy_fourier_eq {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (ξ : ℝ) (σ : ℂ) :
    𝓕 (fun x =>
      (-σ / (2 * (Real.pi : ℂ) * Complex.I)) *
        hilbertTruncatedKernel ε R x) ξ =
      (σ / (Real.pi : ℂ)) *
        (↑(∫ x in ε..R,
          Real.sin (2 * Real.pi * ξ * x) / x) : ℂ) := by
  rw [hilbertTruncated_fourier_oriented hε hεR ξ]
  have hp : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  field_simp [hp, Complex.I_ne_zero] <;> ring

end Nuttall.DeficitI
