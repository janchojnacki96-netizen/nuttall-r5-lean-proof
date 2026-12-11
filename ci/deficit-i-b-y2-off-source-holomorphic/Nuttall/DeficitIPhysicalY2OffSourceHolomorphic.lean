import Nuttall.DeficitIPhysicalY2OffContour
import Nuttall.DeficitIPhysicalHomogeneousY
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Analyticity of the actual homogeneous Y₂ away from its whole
physical upward source. The L¹ numerator is unchanged; the derivative
uses the inverse-square bound from the same positive gap. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set MeasureTheory
open Nuttall.DeficitI.HomogeneousRow
open scoped Topology
noncomputable section

private theorem physical_integral_kernel_hasDerivAt
    {γ g : ℝ → ℂ} {w₀ : ℂ} {δ : ℝ}
    (hγ : Continuous γ) (hg : Integrable g) (hδ : 0 < δ)
    (hgap : ∀ y, δ ≤ ‖γ y-w₀‖)
    (hInt : Integrable (fun y => g y/(γ y-w₀))) :
    HasDerivAt (fun w : ℂ => ∫ y, g y/(γ y-w))
      (∫ y, g y/(γ y-w₀)^2) w₀ := by
  let A (w : ℂ) (y : ℝ) := g y/(γ y-w)
  let A' (w : ℂ) (y : ℝ) := g y/(γ y-w)^2
  let B : Set ℂ := ball w₀ (δ/2)
  let M (y : ℝ) := ((δ/2)^2)⁻¹*‖g y‖
  have hB : B ∈ 𝓝 w₀ := ball_mem_nhds _ (by positivity)
  have hGap (w : ℂ) (hw : w ∈ B) (y : ℝ) : δ/2 ≤ ‖γ y-w‖ := by
    have H := dist_triangle (γ y) w w₀
    simp only [dist_eq_norm] at H
    change w ∈ ball w₀ (δ/2) at hw
    rw [mem_ball,dist_eq_norm] at hw
    linarith [hgap y]
  have hNZ (w : ℂ) (hw : w ∈ B) (y : ℝ) : γ y-w ≠ 0 := by
    intro e
    have H := hGap w hw y
    rw [e,norm_zero] at H
    linarith
  have hMeas (w : ℂ) : Measurable (fun y => (γ y-w)⁻¹) :=
    (measurable_inv : Measurable (fun z : ℂ => z⁻¹)).comp (hγ.measurable.sub measurable_const)
  have hA : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (A w) volume := by
    refine Filter.Eventually.of_forall ?_
    intro w
    have H : AEStronglyMeasurable (g * (fun y => (γ y-w)⁻¹)) volume :=
      hg.aestronglyMeasurable.mul (hMeas w).aestronglyMeasurable
    simp_rw [A,div_eq_mul_inv]
    change AEStronglyMeasurable (g * (fun y => (γ y-w)⁻¹)) volume
    exact H
  have hA' : AEStronglyMeasurable (A' w₀) volume := by
    have H : AEStronglyMeasurable (g * (fun y => ((γ y-w₀)⁻¹)^2)) volume :=
      hg.aestronglyMeasurable.mul ((hMeas w₀).pow_const 2).aestronglyMeasurable
    simp_rw [A',div_eq_mul_inv,← inv_pow]
    change AEStronglyMeasurable (g * (fun y => ((γ y-w₀)⁻¹)^2)) volume
    exact H
  have hBd : ∀ᵐ y ∂volume, ∀ w ∈ B, ‖A' w y‖ ≤ M y := by
    refine Filter.Eventually.of_forall ?_
    intro y w hw
    have hPos : 0 < δ/2 := by positivity
    have hSq : (δ/2)^2 ≤ ‖γ y-w‖^2 :=
      pow_le_pow_left₀ hPos.le (hGap w hw y) _
    change ‖g y/(γ y-w)^2‖ ≤ _
    rw [norm_div,norm_pow]
    calc
      _ ≤ ‖g y‖/((δ/2)^2) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hSq
      _ = _ := by
        change ‖g y‖/((δ/2)^2)=((δ/2)^2)⁻¹*‖g y‖
        rw [div_eq_mul_inv,mul_comm]
  have hM : Integrable M := hg.norm.const_mul _
  have hD : ∀ᵐ y ∂volume, ∀ w ∈ B, HasDerivAt (A · y) (A' w y) w := by
    refine Filter.Eventually.of_forall ?_
    intro y w hw
    have H := (((hasDerivAt_const w (γ y)).sub (hasDerivAt_id w)).inv
      (hNZ w hw y)).const_mul (g y)
    simpa only [A,A',zero_sub,neg_neg,div_eq_mul_inv,neg_div,mul_comm (g y),
      Pi.sub_apply,id_eq,Pi.inv_apply,one_mul] using H
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
      (F:=A) (F':=A') (bound:=M) hB hA hInt hA' hBd hM hD).2

theorem physicalY2_hasDerivAt_off_actual_source
    {n q : ℕ} (c₀ : Fin n → ℂ) {a b τ d : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b)) (hends : χ (-b)=a ∧ χ b=a)
    {w : ℂ} (hoff : w ∉ range (physicalMomentPoint a b χ))
    (hg : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d))) :
    HasDerivAt (fun z => physicalHomogeneousY c₀ a b χ q τ d z 1)
      ((2*(Real.pi:ℂ)*I)⁻¹*(∫ y,
        physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
          (scaledMellinWeight q τ d) y/(physicalMomentPoint a b χ y-w)^2)) w := by
  obtain ⟨δ,hδ,hgap⟩ := physicalMomentPoint_positive_clearance hb hχ hends hoff
  have hγ := physicalMomentPoint_continuous hb hχ hends
  have hInt := physicalY2_integrable_off_contour hb hχ hends hg hoff
  have hD := physical_integral_kernel_hasDerivAt hγ hg hδ hgap hInt
  simp_rw [physicalHomogeneousY_second]
  exact hD.const_mul _

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_hasDerivAt_off_actual_source
