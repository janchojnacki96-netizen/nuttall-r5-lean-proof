import Nuttall.DeficitICauchySignedHeightPair
import Nuttall.DeficitICauchyLpMeasureComparison
import Nuttall.DeficitICauchyArclengthParam
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Arclength-weighted realization of the signed height graph block.
For the graph t ↦ g(t)+it, ds is exactly the declared height density
‖g′(t)+i‖dt; in the oriented integral the density cancels the unit
tangent denominator. There is no orientation sign in the measure. -/

noncomputable section

open Complex MeasureTheory Set Filter
open scoped ENNReal

namespace Nuttall.DeficitI

def cauchyHeightGraphVelocity (m : ℝ) : ℂ := (m : ℂ)+Complex.I

theorem cauchyHeightGraphSpeed_ge_one (m : ℝ) :
    1 ≤ ‖cauchyHeightGraphVelocity m‖ := by
  simpa [cauchyHeightGraphVelocity] using Complex.abs_im_le_norm ((m : ℂ)+Complex.I)

def cauchyHeightGraphArclengthMeasure (μ : Measure ℝ) (m : ℝ → ℝ) : Measure ℝ :=
  μ.withDensity fun t => ENNReal.ofReal ‖cauchyHeightGraphVelocity (m t)‖

def cauchyHeightPairUnitKernel (g g₁ d : ℝ → ℝ) (ε : ℝ) (σ : ℂ) (s t : ℝ) : ℂ :=
  cauchyArcCauchyScale σ *
    (cauchyCurveUnitTangent (cauchyHeightGraphVelocity (g₁ t)) /
      (((g t-g s-ε*d s : ℝ) : ℂ)+((t-s : ℝ) : ℂ)*Complex.I))

private theorem d8HeightGraph_density_cancel
    (g g₁ d : ℝ → ℝ) (ε : ℝ) (σ z : ℂ) (s t : ℝ) :
    ‖cauchyHeightGraphVelocity (g₁ t)‖ • (cauchyHeightPairUnitKernel g g₁ d ε σ s t*z) =
      cauchyHeightPairKernel g g₁ d ε σ s t*z := by
  let v := cauchyHeightGraphVelocity (g₁ t)
  let p : ℂ := ((g t-g s-ε*d s : ℝ) : ℂ)+((t-s : ℝ) : ℂ)*Complex.I
  have hV : 0 < ‖v‖ := zero_lt_one.trans_le (cauchyHeightGraphSpeed_ge_one (g₁ t))
  have hV' : (↑‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  change ‖v‖ • ((cauchyArcCauchyScale σ*(‖v‖⁻¹ • v/p))*z) =
    cauchyArcCauchyScale σ*(v/p)*z
  simp only [Complex.real_smul,Complex.ofReal_inv]
  calc
    _ = ((↑‖v‖ : ℂ)*(↑‖v‖ : ℂ)⁻¹)*(cauchyArcCauchyScale σ*(v/p)*z) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hV',one_mul]

/-- Convert an exact signed Lebesgue-height operator to the source and
target arclength measures. The same representative is retained on
each side. The single loss is sqrt(V) for the target's speed bound;
source speed is at least one, with no small-depth loss. -/
theorem cauchyHeightPair_arclength_of_height
    {μ : Measure ℝ} {g g₁ d m : ℝ → ℝ} {ε V M : ℝ} {σ : ℂ}
    (hg₁ : Measurable g₁) (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hm : ∀ᵐ s ∂μ, ‖cauchyHeightGraphVelocity (m s)‖ ≤ V)
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hT : ‖T‖ ≤ M)
    (hRow : ∀ f : Lp ℂ 2 μ, (T f : ℝ → ℂ) =ᵐ[μ]
      fun s => ∫ t, cauchyHeightPairKernel g g₁ d ε σ s t*f t ∂μ) :
    let ν := cauchyHeightGraphArclengthMeasure μ g₁
    let μt := cauchyHeightGraphArclengthMeasure μ m
    ∃ R : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μt,
      ‖R‖ ≤ Real.sqrt V*M ∧
      ∀ f : Lp ℂ 2 ν, (R f : ℝ → ℂ) =ᵐ[μt]
        fun s => ∫ t, cauchyHeightPairUnitKernel g g₁ d ε σ s t*f t ∂ν := by
  intro ν μt
  have hSource : μ ≤ ν := calc
    μ = μ.withDensity (fun _ => 1) := by rw [withDensity_const,one_smul]
    _ ≤ ν := withDensity_mono <| Filter.Eventually.of_forall fun t => by
      have H := ENNReal.ofReal_le_ofReal (cauchyHeightGraphSpeed_ge_one (g₁ t))
      simpa using H
  have hTarget : μt ≤ ENNReal.ofReal V • μ := calc
    μt ≤ μ.withDensity (fun _ => ENNReal.ofReal V) := withDensity_mono <|
      hm.mono fun _ hs => ENNReal.ofReal_le_ofReal hs
    _ = _ := withDensity_const _
  obtain ⟨E,hE,hER⟩ := cauchyLp_measureComparison (μ := ν) (ν := μ)
    (V := 1) zero_le_one (by simpa using hSource)
  obtain ⟨J,hJ,hJR⟩ := cauchyLp_measureComparison hV hTarget
  let R := J.comp (T.comp E)
  have hTE : ‖T.comp E‖ ≤ M := (ContinuousLinearMap.opNorm_comp_le T E).trans <| calc
    _ ≤ M*1 := mul_le_mul hT (by simpa using hE) (norm_nonneg _) hM
    _ = _ := mul_one _
  have hR : ‖R‖ ≤ Real.sqrt V*M :=
    (ContinuousLinearMap.opNorm_comp_le J (T.comp E)).trans
      (mul_le_mul hJ hTE (norm_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨R,hR,?_⟩
  intro f
  have hPull := (hRow (E f)).filter_mono
    (withDensity_absolutelyContinuous μ (fun t => ENNReal.ofReal
      ‖cauchyHeightGraphVelocity (m t)‖)).ae_le
  filter_upwards [hJR (T (E f)),hPull] with s hs hR
  change R f s = T (E f) s at hs
  have hD : Measurable (fun t => ENNReal.ofReal ‖cauchyHeightGraphVelocity (g₁ t)‖) := by
    unfold cauchyHeightGraphVelocity
    fun_prop
  rw [hs,hR]
  calc
    _ = ∫ t, cauchyHeightPairKernel g g₁ d ε σ s t*f t ∂μ := by
      apply integral_congr_ae
      exact (hER f).mono fun t ht =>
        congrArg (fun z : ℂ => cauchyHeightPairKernel g g₁ d ε σ s t*z) ht
    _ = _ := by
      change _ = ∫ t, _ ∂μ.withDensity _
      rw [integral_withDensity_eq_integral_toReal_smul hD
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        change cauchyHeightPairKernel g g₁ d ε σ s t*f t =
          (ENNReal.ofReal ‖cauchyHeightGraphVelocity (g₁ t)‖).toReal •
            (cauchyHeightPairUnitKernel g g₁ d ε σ s t*f t)
        rw [ENNReal.toReal_ofReal (norm_nonneg _)]
        exact (d8HeightGraph_density_cancel g g₁ d ε σ (f t) s t).symm

end Nuttall.DeficitI
