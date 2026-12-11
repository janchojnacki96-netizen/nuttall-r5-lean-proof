import Nuttall.DeficitICauchyLensEndpointOffContour

/-! The verified diagonal of each actual native endpoint source is
literally the genuine analytic source integral on its signed normal
path, with the original source orientation and native arclength. -/

noncomputable section

open Complex Set MeasureTheory Filter

namespace Nuttall.DeficitI

theorem CauchyAnalyticSource.normal_kernel_integral_eq_apply
    (A : CauchyAnalyticSource) (σ : ℂ) (f : CauchyArcL2) (h s : ℝ) :
    (∫ t in A.support, cauchyArcPhysicalNormalKernel A.point A.tangent σ h s t * f t) =
      A.apply σ f (A.point s+((h:ℂ)*I)*A.tangent s) := by
  simp only [CauchyAnalyticSource.apply,cauchyArcPhysicalNormalKernel,sub_add_eq_sub_sub]

theorem CauchyLensEndpointAssemblyData.diagonal_ae_actual_apply
    (E : CauchyLensEndpointAssemblyData) {ε τ h : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1) (hh : 0 < h)
    (i : CauchyLensEndpointPiece) (f : CauchyArcL2) :
    let A := E.analyticSource i
    (E.diagonal ε τ h i f : ℝ → ℂ) =ᵐ[volume]
      A.support.indicator (fun s =>
        A.apply (ε:ℂ) f (A.point s+((((ε*τ)*h:ℝ):ℂ)*I)*A.tangent s)) := by
  intro A
  have hS : A.support = E.support i := E.analyticSource_support i
  have H := E.diagonal_physical hε hτ hh i f
  rw [← hS] at H
  filter_upwards [H] with s hs
  rw [hs]
  by_cases hsA : s ∈ A.support
  · rw [indicator_of_mem hsA,indicator_of_mem hsA,← A.normal_kernel_integral_eq_apply]
    apply setIntegral_congr_fun A.support_measurable
    intro t htA
    have hsE : s ∈ E.support i := hS ▸ hsA
    have htE : t ∈ E.support i := hS ▸ htA
    have hPs : A.point s = E.point i s := E.analyticSource_point i hsE
    have hPt : A.point t = E.point i t := E.analyticSource_point i htE
    have hVs : A.tangent s = E.velocity i s := E.analyticSource_tangent i hsE
    have hVt : A.tangent t = E.velocity i t := E.analyticSource_tangent i htE
    change cauchyArcPhysicalNormalKernel (E.point i) (E.velocity i) (ε:ℂ) ((ε*τ)*h) s t * f t =
      cauchyArcPhysicalNormalKernel A.point A.tangent (ε:ℂ) ((ε*τ)*h) s t * f t
    simp only [cauchyArcPhysicalNormalKernel,hPs,hPt,hVs,hVt]
  · rw [indicator_of_notMem hsA,indicator_of_notMem hsA]

end Nuttall.DeficitI
