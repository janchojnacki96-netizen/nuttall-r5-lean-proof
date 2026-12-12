import Nuttall.DeficitIILowOrderReduction
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Fin

namespace Nuttall.DeficitII

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- Two-coordinate Fubini, real or complex valued. -/
theorem c7_integral_pair
    {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure α) [SigmaFinite μ]
    (f g : α → 𝕜) :
    (∫ x : Fin 2 → α,
      f (x 0) * g (x 1)
      ∂(Measure.pi (fun _ : Fin 2 => μ))) =
    (∫ y, f y ∂μ) * (∫ y, g y ∂μ) := by
  simpa [Fin.prod_univ_two] using
    (integral_fintype_prod_eq_prod
      (μ := fun _ : Fin 2 => μ)
      (fun i y =>
        if i = (0 : Fin 2) then f y else g y))

theorem c7_pair_integrable
    {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure α) [SigmaFinite μ]
    (f g : α → 𝕜)
    (hf : Integrable f μ)
    (hg : Integrable g μ) :
    Integrable
      (fun x : Fin 2 → α =>
        f (x 0) * g (x 1))
      (Measure.pi (fun _ : Fin 2 => μ)) := by
  let F : Fin 2 → α → 𝕜 :=
    fun i => if i = 0 then f else g
  have hF : ∀ i, Integrable (F i) μ := by
    intro i
    by_cases hi : i = 0 <;>
      simp [F, hi, hf, hg]
  have H :=
    Integrable.fintype_prod
      (μ := fun _ : Fin 2 => μ) hF
  simpa [F, Fin.prod_univ_two] using H

/-- Integral error after freezing a two-point kernel.
The pointwise estimate is needed only on the support
of the product of the two weights. -/
theorem c7_pair_integral_error
    (μ : Measure α) [SigmaFinite μ]
    (f g : α → ℂ)
    (hf : Integrable f μ)
    (hg : Integrable g μ)
    (D : (Fin 2 → α) → ℂ)
    (d : ℂ)
    (η : ℝ)
    (hI : Integrable
      (fun x : Fin 2 → α =>
        D x * (f (x 0) * g (x 1)))
      (Measure.pi (fun _ : Fin 2 => μ)))
    (hlocal : ∀ x : Fin 2 → α,
      f (x 0) ≠ 0 → g (x 1) ≠ 0 →
        ‖D x - d‖ ≤ η) :
    ‖(∫ x : Fin 2 → α,
        D x * (f (x 0) * g (x 1))
        ∂(Measure.pi (fun _ : Fin 2 => μ))) -
      d * ((∫ y, f y ∂μ) *
        (∫ y, g y ∂μ))‖ ≤
    η * ((∫ y, ‖f y‖ ∂μ) *
      (∫ y, ‖g y‖ ∂μ)) := by
  let P := Measure.pi (fun _ : Fin 2 => μ)

  have hp := c7_pair_integrable μ f g hf hg

  have hc : Integrable
      (fun x : Fin 2 → α =>
        d * (f (x 0) * g (x 1))) P :=
    hp.const_mul d

  have hdiff : Integrable
      (fun x : Fin 2 → α =>
        (D x - d) * (f (x 0) * g (x 1))) P := by
    simpa only [sub_mul] using hI.sub' hc

  have hn := c7_pair_integrable μ
    (fun y => ‖f y‖)
    (fun y => ‖g y‖)
    hf.norm hg.norm

  have hb (x : Fin 2 → α) :
      ‖(D x - d) * (f (x 0) * g (x 1))‖ ≤
        η * (‖f (x 0)‖ * ‖g (x 1)‖) := by
    by_cases hfx : f (x 0) = 0
    · simp [hfx]
    by_cases hgx : g (x 1) = 0
    · simp [hgx]
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hlocal x hfx hgx)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

  calc
    _ = ‖∫ x : Fin 2 → α,
          (D x - d) * (f (x 0) * g (x 1))
          ∂P‖ := by
      congr 1
      simp only [sub_mul]
      rw [integral_sub hI hc,
        integral_const_mul, c7_integral_pair]
    _ ≤ ∫ x : Fin 2 → α,
          ‖(D x - d) *
            (f (x 0) * g (x 1))‖ ∂P :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : Fin 2 → α,
          η * (‖f (x 0)‖ * ‖g (x 1)‖) ∂P :=
      integral_mono hdiff.norm
        (hn.const_mul η) hb
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun x : ℝ => η * x)
        (c7_integral_pair (𝕜 := ℝ) μ (fun y => ‖f y‖) (fun y => ‖g y‖))

/-- Both mixed orders cancel the factor 2! exactly.
No symmetry assumption on K is needed. -/
theorem c7_mixed_frozen
    (μ : Measure α) [SigmaFinite μ]
    (K : α → α → ℂ)
    (a b : α)
    (u v : α → ℂ) :
    ((∫ x : Fin 2 → α,
        c7PairDet K a b *
          (u (x 0) * v (x 1))
        ∂(Measure.pi (fun _ : Fin 2 => μ))) +
      (∫ x : Fin 2 → α,
        c7PairDet K b a *
          (v (x 0) * u (x 1))
        ∂(Measure.pi (fun _ : Fin 2 => μ)))) /
      2 =
    c7PairDet K a b *
      ((∫ y, u y ∂μ) *
        (∫ y, v y ∂μ)) := by
  rw [c7_pair_swap K b a]
  simp only [integral_const_mul, c7_integral_pair]
  ring

end

end Nuttall.DeficitII
