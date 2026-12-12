import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitI
open Complex Filter Metric Set MeasureTheory
open scoped Topology
noncomputable section

theorem cauchy_weighted_integral_hasDerivAt_of_ae_gap
    {γ g : ℝ → ℂ} {w₀ : ℂ} {δ : ℝ} {μ : Measure ℝ}
    (hγ : Measurable γ) (hg : Integrable g μ) (hδ : 0 < δ)
    (hgap : ∀ᵐ y ∂μ, δ ≤ ‖γ y-w₀‖) :
    HasDerivAt (fun w : ℂ => ∫ y, g y/(γ y-w) ∂μ)
      (∫ y, g y/(γ y-w₀)^2 ∂μ) w₀ := by
  let A (w : ℂ) (y : ℝ) := g y/(γ y-w)
  let A' (w : ℂ) (y : ℝ) := g y/(γ y-w)^2
  let B : Set ℂ := ball w₀ (δ/2)
  let M (y : ℝ) := ((δ/2)^2)⁻¹*‖g y‖
  have hB : B ∈ 𝓝 w₀ := ball_mem_nhds _ (by positivity)
  have hGap (w : ℂ) (hw : w ∈ B) (y : ℝ) (hy : δ ≤ ‖γ y-w₀‖) : δ/2 ≤ ‖γ y-w‖ := by
    have H := dist_triangle (γ y) w w₀
    simp only [dist_eq_norm] at H
    change w ∈ ball w₀ (δ/2) at hw
    rw [mem_ball,dist_eq_norm] at hw
    linarith [hy]
  have hNZ (w : ℂ) (hw : w ∈ B) (y : ℝ) (hy : δ ≤ ‖γ y-w₀‖) : γ y-w ≠ 0 := by
    intro e
    have H := hGap w hw y hy
    rw [e,norm_zero] at H
    linarith
  have hMeas (w : ℂ) : Measurable (fun y => (γ y-w)⁻¹) :=
    (measurable_inv : Measurable (fun z : ℂ => z⁻¹)).comp (hγ.sub measurable_const)
  have hA : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (A w) μ := by
    refine Filter.Eventually.of_forall ?_
    intro w
    have H : AEStronglyMeasurable (g * (fun y => (γ y-w)⁻¹)) μ :=
      hg.aestronglyMeasurable.mul (hMeas w).aestronglyMeasurable
    simp_rw [A,div_eq_mul_inv]
    change AEStronglyMeasurable (g * (fun y => (γ y-w)⁻¹)) μ
    exact H
  have hInt : Integrable (A w₀) μ := by
    have hm : AEStronglyMeasurable (A w₀) μ := by
      simp_rw [A,div_eq_mul_inv]
      change AEStronglyMeasurable (g * (fun y => (γ y-w₀)⁻¹)) μ
      exact hg.aestronglyMeasurable.mul (hMeas w₀).aestronglyMeasurable
    apply (hg.norm.const_mul δ⁻¹).mono' hm
    filter_upwards [hgap] with y hy
    change ‖g y/(γ y-w₀)‖ ≤ δ⁻¹*‖g y‖
    rw [norm_div]
    calc
      _ ≤ ‖g y‖/δ := div_le_div_of_nonneg_left (norm_nonneg _) hδ hy
      _ = _ := by rw [div_eq_mul_inv,mul_comm]
  have hA' : AEStronglyMeasurable (A' w₀) μ := by
    have H : AEStronglyMeasurable (g * (fun y => ((γ y-w₀)⁻¹)^2)) μ :=
      hg.aestronglyMeasurable.mul ((hMeas w₀).pow_const 2).aestronglyMeasurable
    simp_rw [A',div_eq_mul_inv,← inv_pow]
    change AEStronglyMeasurable (g * (fun y => ((γ y-w₀)⁻¹)^2)) μ
    exact H
  have hBd : ∀ᵐ y ∂μ, ∀ w ∈ B, ‖A' w y‖ ≤ M y := by
    filter_upwards [hgap] with y hy
    intro w hw
    have hPos : 0 < δ/2 := by positivity
    have hSq : (δ/2)^2 ≤ ‖γ y-w‖^2 :=
      pow_le_pow_left₀ hPos.le (hGap w hw y hy) _
    change ‖g y/(γ y-w)^2‖ ≤ _
    rw [norm_div,norm_pow]
    calc
      _ ≤ ‖g y‖/((δ/2)^2) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hSq
      _ = _ := by
        change ‖g y‖/((δ/2)^2)=((δ/2)^2)⁻¹*‖g y‖
        rw [div_eq_mul_inv,mul_comm]
  have hM : Integrable M μ := hg.norm.const_mul _
  have hD : ∀ᵐ y ∂μ, ∀ w ∈ B, HasDerivAt (A · y) (A' w y) w := by
    filter_upwards [hgap] with y hy
    intro w hw
    have H := (((hasDerivAt_const w (γ y)).sub (hasDerivAt_id w)).inv
      (hNZ w hw y hy)).const_mul (g y)
    simpa only [A,A',zero_sub,neg_neg,div_eq_mul_inv,neg_div,mul_comm (g y),
      Pi.sub_apply,id_eq,Pi.inv_apply,one_mul] using H
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
      (F:=A) (F':=A') (bound:=M) hB hA hInt hA' hBd hM hD).2

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.cauchy_weighted_integral_hasDerivAt_of_ae_gap
