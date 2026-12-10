module

public import Nuttall.DeficitICauchyNormalPhysical
public import Nuttall.DeficitIHilbertStrongLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory FourierTransform Filter Set
open scoped FourierTransform Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The boundary symbol has no exponential damping. -/
theorem cauchyNormalSymbol_zero
    (p q : ℂ) (ξ : ℝ) :
    cauchyNormalSymbol 0 p q ξ =
      (p + q * (Real.sign ξ : ℂ)) / 2 := by
  simp [cauchyNormalSymbol, cauchyNormalDecay]

theorem cauchyNormalOperator_zero_fourier_ae
    (p q : ℂ)
    (F : Lp E 2 (volume : Measure ℝ)) :
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      (𝓕 (cauchyNormalOperator 0 p q F)) ξ =
        ((p + q * (Real.sign ξ : ℂ)) / 2) •
          (𝓕 F) ξ := by

  simpa only [max_self, cauchyNormalSymbol_zero] using
    cauchyNormalOperator_fourier_ae 0 p q F

/-- Genuine right-neighborhood strong limit.
The same proof treats all Poisson, odd, and full
normal Cauchy operators. -/
theorem cauchyNormalOperator_strongLimit
    (p q : ℂ)
    (F : Lp E 2 (volume : Measure ℝ)) :
    Tendsto
      (fun h : ℝ =>
        cauchyNormalOperator h p q F)
      (𝓝[>] (0 : ℝ))
      (𝓝 (cauchyNormalOperator 0 p q F)) := by

  unfold cauchyNormalOperator

  refine l2FourierMultiplier_strong_tendsto
    (fun h : ℝ =>
      cauchyNormalSymbol_memLp_top
        (h := max h 0)
        (le_max_right h 0) p q)
    (cauchyNormalSymbol_memLp_top
      (h := max (0 : ℝ) 0)
      (le_max_right (0 : ℝ) 0) p q)
    (M := (‖p‖ + ‖q‖) / 2)
    (by positivity)
    (Eventually.of_forall (fun h : ℝ =>
      cauchyNormalSymbol_norm_le
        (le_max_right h 0) p q))
    (cauchyNormalSymbol_norm_le
      (le_max_right (0 : ℝ) 0) p q)
    ?_ F

  intro ξ

  have hc : Continuous
      (fun h : ℝ =>
        cauchyNormalSymbol (max h 0) p q ξ) := by
    unfold cauchyNormalSymbol cauchyNormalDecay
    fun_prop

  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem cauchyNormalPoisson_strongLimit
    (F : Lp E 2 (volume : Measure ℝ)) :
    Tendsto
      (fun h : ℝ =>
        cauchyNormalOperator h 1 0 F)
      (𝓝[>] (0 : ℝ))
      (𝓝 (cauchyNormalOperator 0 1 0 F)) :=
  cauchyNormalOperator_strongLimit 1 0 F

theorem cauchyNormalOdd_strongLimit
    (F : Lp E 2 (volume : Measure ℝ)) :
    Tendsto
      (fun h : ℝ =>
        cauchyNormalOperator h 0 1 F)
      (𝓝[>] (0 : ℝ))
      (𝓝 (cauchyNormalOperator 0 0 1 F)) :=
  cauchyNormalOperator_strongLimit 0 1 F

theorem cauchyNormal_full_strongLimit
    (σ : ℂ) (τ : ℝ)
    (F : Lp E 2 (volume : Measure ℝ)) :
    Tendsto
      (fun h : ℝ =>
        cauchyNormalOperator h
          (σ * (τ : ℂ)) σ F)
      (𝓝[>] (0 : ℝ))
      (𝓝 (cauchyNormalOperator 0
        (σ * (τ : ℂ)) σ F)) :=
  cauchyNormalOperator_strongLimit
    (σ * (τ : ℂ)) σ F

end Nuttall.DeficitI

