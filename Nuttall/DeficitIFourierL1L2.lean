module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap ContDiff

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The L² extension equals the ordinary Fourier integral on L¹ ∩ L².
The ordinary Fourier integral is not assumed to be in L² beforehand. -/
theorem fourier_L1_L2_ae_eq {f : ℝ → E}
    (h1 : Integrable f volume) (h2 : MemLp f 2 volume) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      (𝓕 (h2.toLp f)) x = 𝓕 f x := by
  let F : Lp E 2 (volume : Measure ℝ) := h2.toLp f
  let G : Lp E 2 (volume : Measure ℝ) := 𝓕 F
  change (⇑G) =ᵐ[volume] 𝓕 f
  have hL : Continuous (fun p : ℝ × ℝ => innerₗ ℝ p.1 p.2) := by
    simpa only [innerₗ_apply_apply] using
      (continuous_inner : Continuous (fun p : ℝ × ℝ => inner ℝ p.1 p.2))
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous
      (L := innerₗ ℝ) Real.continuous_fourierChar hL h1
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp G).locallyIntegrable (by norm_num)) hcont.locallyIntegrable
  intro g hgSmooth hgCompact
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) :=
    hgCompact.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let ψ : SchwartzMap ℝ ℂ := hc.toSchwartzMap hs
  have hreal (x : ℝ) (v : E) : ψ x • v = g x • v := by
    change (algebraMap ℝ ℂ (g x)) • v = g x • v
    exact algebraMap_smul ℂ (g x) v
  have hd := congrArg (fun T : TemperedDistribution ℝ E => T ψ)
    (Lp.fourier_toTemperedDistribution_eq F)
  change (𝓕 (Lp.toTemperedDistribution F)) ψ =
    Lp.toTemperedDistribution G ψ at hd
  rw [TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at hd
  have hswap : (∫ x : ℝ, (𝓕 ψ) x • f x) =
      ∫ x : ℝ, ψ x • (𝓕 f) x := by
    have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) (μ := volume) (ν := volume)
      Real.continuous_fourierChar hL ψ.integrable h1
    rw [flip_innerₗ] at hh
    exact hh
  calc
    _ = ∫ x : ℝ, ψ x • G x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => (hreal x _).symm)
    _ = ∫ x : ℝ, (𝓕 ψ) x • F x := hd.symm
    _ = ∫ x : ℝ, (𝓕 ψ) x • f x := by
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx
      change (𝓕 ψ) x • (h2.toLp f) x = (𝓕 ψ) x • f x
      rw [hx]
    _ = ∫ x : ℝ, ψ x • (𝓕 f) x := hswap
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => hreal x _)

/-- Square integrability of the ordinary Fourier integral is a conclusion. -/
theorem fourier_L1_L2_memLp {f : ℝ → E}
    (h1 : Integrable f volume) (h2 : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume :=
  (memLp_congr_ae (fourier_L1_L2_ae_eq h1 h2)).mp
    (Lp.memLp (𝓕 (h2.toLp f)))

end Nuttall.DeficitI
