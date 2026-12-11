import Nuttall.DeficitIPhysicalY2OffContour
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! At a regular upper vertical point the complement of a short height
window is continuously shared by both banks. The finite local piece
is literally the upward constant-x Cauchy integral, with tangent I. -/
namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory Metric TruncatedDeformation
open scoped Topology Interval
noncomputable section

theorem physicalY2_regular_vertical_tail_continuous
    {a b c η : ℝ} {χ χ' : ℝ → ℝ} {P : Polynomial ℂ} {ω : ℂ → ℂ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a) (hη : 0 < η)
    (hg : Integrable (physicalMomentDensity a b χ χ' P ω)) :
    let S := Ioc (c-η) (c+η)
    ContinuousAt (fun w : ℂ => ∫ y in Sᶜ,
      physicalMomentDensity a b χ χ' P ω y / (physicalMomentPoint a b χ y-w)) (cartPoint a c) := by
  intro S
  let g := physicalMomentDensity a b χ χ' P ω
  let γ := physicalMomentPoint a b χ
  let w₀ := cartPoint a c
  let μ := volume.restrict Sᶜ
  have hS : MeasurableSet S := measurableSet_Ioc
  have hγ : Continuous γ := physicalMomentPoint_continuous hb hχ hends
  have hY : ∀ᵐ y ∂μ, y ∈ Sᶜ := ae_restrict_mem hS.compl
  have hw₀ : w₀.im = c := cartPoint_im _ _
  have hGap (w : ℂ) (hw : |w.im-c| < η/2) (y : ℝ) (hy : y ∈ Sᶜ) :
      η/2 ≤ ‖γ y-w‖ := by
    have hbnd := Complex.abs_im_le_norm (γ y-w)
    change |(physicalMomentPoint a b χ y-w).im| ≤ _ at hbnd
    rw [Complex.sub_im,physicalMomentPoint_im] at hbnd
    refine le_trans ?_ hbnd
    obtain ⟨hl,hr⟩ := abs_lt.mp hw
    simp only [S, mem_compl_iff,mem_Ioc,not_and_or,not_lt,not_le] at hy
    rcases hy with hy|hy
    · rw [abs_of_nonpos (by linarith : y-w.im ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ y-w.im)]
      linarith
  have hNear : ∀ᶠ w : ℂ in 𝓝 w₀, |w.im-c| < η/2 := by
    have ht : Tendsto (fun w : ℂ => |w.im-c|) (𝓝 w₀) (𝓝 (0:ℝ)) := by
      have H : Continuous (fun w : ℂ => |w.im-c|) := by fun_prop
      have H' : ContinuousAt (fun w : ℂ => |w.im-c|) w₀ := H.continuousAt
      change Tendsto (fun w : ℂ => |w.im-c|) (𝓝 w₀) (𝓝 |w₀.im-c|) at H'
      simpa only [hw₀,sub_self,abs_zero] using H'
    exact ht.eventually (Iio_mem_nhds (by positivity))
  change Tendsto (fun w : ℂ => ∫ y, g y / (γ y-w) ∂μ) (𝓝 w₀)
    (𝓝 (∫ y, g y / (γ y-w₀) ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence (fun y => (2/η)*‖g y‖) ?_ ?_
    ((hg.norm.const_mul (2/η)).integrableOn) ?_
  · exact Eventually.of_forall fun w => by
      simp_rw [div_eq_mul_inv]
      change AEStronglyMeasurable (g * (fun y => (γ y-w)⁻¹)) μ
      have hg' : Integrable g μ := hg.integrableOn
      have hi : Measurable (fun y => (γ y-w)⁻¹) :=
        (measurable_inv : Measurable (fun z : ℂ => z⁻¹)).comp
          (hγ.measurable.sub measurable_const)
      exact hg'.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · filter_upwards [hNear] with w hw
    filter_upwards [hY] with y hy
    rw [norm_div]
    calc
      _ ≤ ‖g y‖/(η/2) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hGap w hw y hy)
      _ = _ := by ring
  · filter_upwards [hY] with y hy
    have hG := hGap w₀ (by rw [hw₀,sub_self,abs_zero]; positivity) y hy
    have hn : γ y-w₀ ≠ 0 := by
      intro e
      rw [e,norm_zero] at hG
      linarith
    have hc : ContinuousAt (fun w : ℂ => g y / (γ y-w)) w₀ :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) hn
    exact hc

theorem physicalY2_regular_vertical_split
    {a b c η : ℝ} {χ χ' : ℝ → ℝ} {P : Polynomial ℂ} {ω : ℂ → ℂ}
    (hη : 0 < η) (hAbove : b < c-η) {w : ℂ}
    (hRow : Integrable (fun y => physicalMomentDensity a b χ χ' P ω y /
      (physicalMomentPoint a b χ y-w))) :
    let S := Ioc (c-η) (c+η)
    let k : ℂ := (2*(Real.pi:ℂ)*I)⁻¹
    k*(∫ y, physicalMomentDensity a b χ χ' P ω y / (physicalMomentPoint a b χ y-w)) =
      k*(∫ y in (c-η)..(c+η), P.eval (cartPoint a y)*ω (cartPoint a y) /
        (cartPoint a y-w)*I) +
      k*(∫ y in Sᶜ, physicalMomentDensity a b χ χ' P ω y / (physicalMomentPoint a b χ y-w)) := by
  intro S k
  have hloc :
      (∫ y in S, physicalMomentDensity a b χ χ' P ω y / (physicalMomentPoint a b χ y-w)) =
      ∫ y in (c-η)..(c+η), P.eval (cartPoint a y)*ω (cartPoint a y) /
        (cartPoint a y-w)*I := by
    rw [intervalIntegral.integral_of_le (by linarith : c-η ≤ c+η)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hnot : y ∉ Ioo (-b) b := fun H => (not_lt_of_ge
      (le_of_lt (hAbove.trans hy.1))) H.2
    simp only [physicalMomentDensity,physicalMomentPoint,physicalMomentTangent,if_neg hnot]
    ring
  rw [← hloc,← mul_add,integral_add_compl measurableSet_Ioc hRow]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_regular_vertical_tail_continuous
#print axioms Nuttall.DeficitI.physicalY2_regular_vertical_split
