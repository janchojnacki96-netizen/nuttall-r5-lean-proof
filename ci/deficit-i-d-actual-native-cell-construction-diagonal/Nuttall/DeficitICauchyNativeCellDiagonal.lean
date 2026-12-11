import Nuttall.DeficitICauchyActualNativeShortRadialSources

/-! Transport the already verified short-arc physical normal row to
the exact source point/tangent representatives on native support.
Only their proved pointwise translations are used, never equality
of closed point sets as a parametrization argument. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace Nuttall.DeficitI.CauchyNativeParentArcCell

variable {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L a κ ℓ : ℝ}

/-- The same true local arclength model generates the padded L²
normal operator at h≠0 and its two one-sided boundary operators. -/
def normalOp (D : CauchyNativeParentArcCell A γ v L a κ ℓ) (σ : ℂ) (τ h : ℝ) :
    CauchyArcOp := cauchyArcNormalOp D.shortData σ τ h

theorem normalOp_ae_physical (D : CauchyNativeParentArcCell A γ v L a κ ℓ)
    {h : ℝ} (hh : 0 < h) (σ : ℂ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1)
    (f : CauchyArcL2) :
    (D.normalOp σ τ h f : ℝ → ℂ) =ᵐ[volume]
      A.support.indicator (fun s => ∫ t in A.support,
        cauchyArcPhysicalNormalKernel A.point A.tangent σ (τ*h) s t * f t) := by
  have H := cauchyArcNormalOp_physical D.shortData hh σ τ hτ f
  rw [← D.support] at H
  filter_upwards [H] with s hs
  change (D.normalOp σ τ h f : ℝ → ℂ) s = _
  rw [show (D.normalOp σ τ h f : ℝ → ℂ) s = _ from hs]
  by_cases hS : s ∈ A.support
  · rw [indicator_of_mem hS,indicator_of_mem hS]
    apply setIntegral_congr_fun A.support_measurable
    intro t ht
    simp only [cauchyArcPhysicalNormalKernel,D.point hS,D.point ht,D.tangent hS,D.tangent ht]
  · rw [indicator_of_notMem hS,indicator_of_notMem hS]

theorem normalOp_strongLimit (D : CauchyNativeParentArcCell A γ v L a κ ℓ)
    (σ : ℂ) (τ : ℝ) (f : CauchyArcL2) :
    Tendsto (fun h => D.normalOp σ τ h f) (𝓝[>] (0:ℝ))
      (𝓝 (D.normalOp σ τ 0 f)) :=
  cauchyArcNormalOp_strongLimit D.shortData σ τ f

theorem normalOp_jump (D : CauchyNativeParentArcCell A γ v L a κ ℓ) (σ : ℂ) :
    D.normalOp σ 1 0-D.normalOp σ (-1) 0 = σ • cauchyArcL2Projection ℓ :=
  cauchyArcNormalOp_jump D.shortData σ

end Nuttall.DeficitI.CauchyNativeParentArcCell
