import Nuttall.DeficitICauchyParameterTransport
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Changing the L² measure by a bounded density, without changing the
representative function. This is not an identification of its norm
unless the two measures agree. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace Nuttall.DeficitI

theorem cauchyLp_measureComparison {μ ν : Measure ℝ} {V : ℝ}
    (hV : 0 ≤ V) (h : ν ≤ ENNReal.ofReal V • μ) :
    ∃ E : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν,
      ‖E‖ ≤ Real.sqrt V ∧
      ∀ f : Lp ℂ 2 μ, (E f : ℝ → ℂ) =ᵐ[ν] f := by
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul h
  let F (f : Lp ℂ 2 μ) : Lp ℂ 2 ν :=
    ((Lp.memLp f).of_measure_le_smul ENNReal.ofReal_ne_top h).toLp f
  have ha (f : Lp ℂ 2 μ) : (F f : ℝ → ℂ) =ᵐ[ν] f :=
    ((Lp.memLp f).of_measure_le_smul ENNReal.ofReal_ne_top h).coeFn_toLp
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := F
      map_add' := by
        intro f g
        apply Lp.ext
        have hfg := (Lp.coeFn_add f g).filter_mono hac.ae_le
        filter_upwards [ha (f+g),ha f,ha g,hfg,Lp.coeFn_add (F f) (F g)]
          with x h1 h2 h3 h4 h5
        change F (f+g) x = (F f+F g) x
        rw [h1,h4,h5,Pi.add_apply,Pi.add_apply,h2,h3]
      map_smul' := by
        intro c f
        apply Lp.ext
        have hcf := (Lp.coeFn_smul c f).filter_mono hac.ae_le
        filter_upwards [ha (c • f),ha f,hcf,Lp.coeFn_smul c (F f)]
          with x h1 h2 h3 h4
        change F (c • f) x = (c • F f) x
        rw [h1,h3,h4,Pi.smul_apply,Pi.smul_apply,h2] }
  have hb (f : Lp ℂ 2 μ) : ‖F f‖ ≤ Real.sqrt V * ‖f‖ := by
    have h₂ : ((1 : ℝ≥0∞)/2).toReal = (1 : ℝ)/2 := by norm_num
    have H := eLpNorm_le_of_measure_le_smul (f := (f : ℝ → ℂ)) (p := (2 : ℝ≥0∞)) h
    rw [h₂,smul_eq_mul] at H
    rw [Lp.norm_def (F f),eLpNorm_congr_ae (ha f),Lp.norm_def f]
    have H₀ := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (Lp.eLpNorm_ne_top f)) H
    rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hV,← Real.sqrt_eq_rpow] at H₀
    exact H₀
  let E := L.mkContinuous (Real.sqrt V) hb
  exact ⟨E,ContinuousLinearMap.opNorm_le_bound E (Real.sqrt_nonneg V) hb,ha⟩

end Nuttall.DeficitI
