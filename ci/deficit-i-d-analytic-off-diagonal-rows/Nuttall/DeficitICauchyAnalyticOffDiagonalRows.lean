import Nuttall.DeficitICauchyAnalyticRow
import Nuttall.DeficitICauchyLensEndpointBlock

/-! Actual off-diagonal normal-row convergence at every target
anchor outside the closed source, then almost everywhere for its
verified padded L² block. This uses holomorphy of the unshifted
physical source transform, not a false common fixed-offset operator
bound near touching vertices. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace Nuttall.DeficitI

theorem CauchyAnalyticSource.tendsto_apply_normal_of_offContour
    (B : CauchyAnalyticSource) (σ : ℂ) (f : CauchyArcL2)
    {z : ℂ} (hz : z ∉ B.closedSource) (v : ℂ) (τ : ℝ) :
    Tendsto (fun h : ℝ => B.apply σ f (z+(((τ*h:ℝ):ℂ)*I)*v)) (𝓝[>] (0:ℝ))
      (𝓝 (B.apply σ f z)) := by
  let W : ℝ → ℂ := fun h => z+(((τ*h:ℝ):ℂ)*I)*v
  have hW : Continuous W := by
    unfold W
    fun_prop
  have hW0 : W 0 = z := by simp [W]
  have hWC : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 z) := by
    simpa only [hW0] using (hW.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (B.hasDerivAt_offContour σ f hz).continuousAt.tendsto.comp hWC

/-- For the exact off-diagonal normalized Cauchy block, both physical
normal sides have the same actual a.e. row. The real multiplier τ
can include the target orientation without changing the result. -/
theorem CauchyEndpointBlockRep.tendsto_actual_offDiagonal
    {A B : CauchyAnalyticSource} {σ : ℂ} {T : CauchyArcOp}
    (H : CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T)
    (hAnchors : ∀ᵐ s ∂volume.restrict A.support, A.point s ∉ B.closedSource)
    (f : CauchyArcL2) (τ : ℝ) :
    ∀ᵐ s ∂volume.restrict A.support,
      Tendsto (fun h : ℝ =>
        B.apply σ f (A.point s+(((τ*h:ℝ):ℂ)*I)*A.tangent s))
        (𝓝[>] (0:ℝ)) (𝓝 ((T f : ℝ → ℂ) s)) := by
  filter_upwards [ae_restrict_mem A.support_measurable,hAnchors,ae_restrict_of_ae (H f)]
    with s hs hOff hRow
  have hEq : (T f : ℝ → ℂ) s = B.apply σ f (A.point s) := by
    simpa only [cauchySeparatedPhysicalApply,indicator_of_mem hs,CauchyAnalyticSource.apply] using hRow
  rw [hEq]
  exact B.tendsto_apply_normal_of_offContour σ f hOff (A.tangent s) τ

end Nuttall.DeficitI
