import Nuttall.DeficitIPhysicalY2OffContour
import Nuttall.DeficitICauchyWeightedAEDerivative
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Nuttall.DeficitI
open Complex Set MeasureTheory
noncomputable section

/-- The literal complement of a short height window is one analytic
term on both K banks. The two infinite rays are retained; only
the height separation from the removed finite strip enters here. -/
theorem physicalY2_regular_cut_tail_analytic
    {a b c η : ℝ} {χ χ' : ℝ → ℝ} {P : Polynomial ℂ} {ω : ℂ → ℂ}
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hη : 0 < η) (hg : Integrable (physicalMomentDensity a b χ χ' P ω)) :
    let S := Ioc (c-η) (c+η)
    let k : ℂ := (2*(Real.pi:ℂ)*I)⁻¹
    AnalyticOnNhd ℂ (fun w => k*(∫ y in Sᶜ,
      physicalMomentDensity a b χ χ' P ω y/(physicalMomentPoint a b χ y-w)))
      {w : ℂ | |w.im-c| < η/2} := by
  intro S k
  let γ := physicalMomentPoint a b χ
  let g := physicalMomentDensity a b χ χ' P ω
  let μ := volume.restrict Sᶜ
  let U := {w : ℂ | |w.im-c| < η/2}
  have hU : IsOpen U := isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const
  have hγ : Measurable γ := (physicalMomentPoint_continuous hχ hEnds).measurable
  have hμ : Integrable g μ := hg.integrableOn
  have hFinal : DifferentiableOn ℂ (fun w => k*(∫ y, g y/(γ y-w) ∂μ)) U := by
    intro w hw
    have hw' : |w.im-c| < η/2 := hw
    have hGap : ∀ᵐ y ∂μ, η/2 ≤ ‖γ y-w‖ := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc.compl] with y hy
      have hI := Complex.abs_im_le_norm (γ y-w)
      change |(physicalMomentPoint a b χ y-w).im| ≤ _ at hI
      rw [Complex.sub_im,physicalMomentPoint_im] at hI
      refine le_trans ?_ hI
      rcases abs_lt.mp hw' with ⟨hl,hr⟩
      change y ∉ Ioc (c-η) (c+η) at hy
      simp only [mem_Ioc,not_and_or,not_lt,not_le] at hy
      rcases hy with H|H
      · rw [abs_of_nonpos (by linarith : y-w.im ≤ 0)]
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ y-w.im)]
        linarith
    have h := cauchy_weighted_integral_hasDerivAt_of_ae_gap hγ hμ
      (by positivity : 0 < η/2) hGap
    exact (h.const_mul k).differentiableAt.differentiableWithinAt
  exact hFinal.analyticOnNhd hU

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_regular_cut_tail_analytic
