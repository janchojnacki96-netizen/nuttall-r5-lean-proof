import Nuttall.DeficitIPhysicalY2RegularVerticalTraces
import Nuttall.DeficitIPhysicalHomogeneousYReflection
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow OuterLog
open scoped Topology ComplexConjugate
noncomputable section

private theorem bankNorm_near {f : ℂ → ℂ} {w₀ v : ℂ} {s : Set ℂ}
    (h : Tendsto f (𝓝[s] w₀) (𝓝 v)) :
    ∀ᶠ w in 𝓝 w₀, w ∈ s → ‖f w‖ < ‖v‖+1 := by
  have ht : Tendsto (fun z : ℂ => ‖z‖) (𝓝 v) (𝓝 ‖v‖) := continuous_norm.continuousAt
  have hnear := (ht.comp h).eventually (Iio_mem_nhds (show ‖v‖ < ‖v‖+1 by linarith))
  exact eventually_nhdsWithin_iff.mp hnear

theorem physical_upper_vertical_Y₂_local_envelope
    {n q : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ)) {a b c : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a) (hc : b < c) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d)) →
    ∃ M : ℝ, ∀ᶠ w in 𝓝 (cartPoint a c), w.re ≠ a →
      ‖physicalHomogeneousY c₀ a b χ q τ d w 1‖ ≤ M := by
  intro X eps d hClear hg
  let η := (c-b)/2
  have hη : 0 < η := by dsimp only [η]; linarith
  have habove : b < c-η := by dsimp only [η]; linarith
  obtain ⟨yp,ym,hp,hm,_⟩ := physicalY2_regular_upper_vertical_traces c₀ hq τ hX hb
    hχ hEnds hη (by norm_num : (0:ℝ)<1) habove hClear hg
  refine ⟨max (‖yp‖+1) (‖ym‖+1),?_⟩
  filter_upwards [bankNorm_near hp,bankNorm_near hm] with w hw he
  intro hNe
  rcases lt_or_gt_of_ne hNe with hl|hr
  · exact (hw hl).le.trans (le_max_left _ _)
  · exact (he hr).le.trans (le_max_right _ _)

theorem physical_density_integrable_conjugate_coefficients
    {n q : ℕ} (c₀ : Fin n → ℂ) {a b τ d : ℝ} {χ : ℝ → ℝ}
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hg : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d))) :
    Integrable (physicalMomentDensity a b χ (deriv χ)
      (kernelPolynomial (fun k => conj (c₀ k))) (scaledMellinWeight q τ d)) := by
  let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀) (scaledMellinWeight q τ d)
  let g' := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial (fun k => conj (c₀ k)))
    (scaledMellinWeight q τ d)
  have hConj : Integrable (fun y => conj (g y)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
  have hN : Integrable (fun y => -conj (g y)) := hConj.neg
  have hG : Integrable (fun y : ℝ => g' (-y)) := by
    apply hN.congr
    exact Eventually.of_forall fun y => (physicalMomentDensity_height_reflection hEven hDeriv
      (fun x => scaledMellinWeight_schwarz q τ d (physicalMomentPoint a b χ x)) c₀ y).symm
  apply (MeasureTheory.integrable_comp_mul_left_iff g' (by norm_num : (-1:ℝ) ≠ 0)).mp
  simpa only [neg_mul,one_mul] using hG

theorem physical_lower_vertical_Y₂_local_envelope
    {n q : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ)) {a b c : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hc : c < -b) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d)) →
    ∃ M : ℝ, ∀ᶠ w in 𝓝 (cartPoint a c), w.re ≠ a →
      ‖physicalHomogeneousY c₀ a b χ q τ d w 1‖ ≤ M := by
  intro X eps d hClear hg
  have hgu := physical_density_integrable_conjugate_coefficients c₀ hEven hDeriv hg
  obtain ⟨M,hM⟩ := physical_upper_vertical_Y₂_local_envelope hq (fun k => conj (c₀ k))
    τ hX hb hχ hEnds (by linarith : b < -c) hClear hgu
  have hZ : conj (cartPoint a c) = cartPoint a (-c) := by
    apply Complex.ext
    · simp only [Complex.conj_re,cartPoint_re]
    · simp only [Complex.conj_im,cartPoint_im]
  have hT : Tendsto (conj : ℂ → ℂ) (𝓝 (cartPoint a c)) (𝓝 (cartPoint a (-c))) := by
    rw [← hZ]
    exact Complex.continuous_conj.continuousAt
  refine ⟨M,?_⟩
  filter_upwards [hT.eventually hM] with w hw
  intro hNe
  have hNe' : (conj w).re ≠ a := by simpa only [Complex.conj_re] using hNe
  have hB := hw hNe'
  rw [physicalHomogeneousY_height_reflection hEven
    (fun y hy => (hDeriv y hy).differentiableAt) c₀ q τ d w 1, Complex.norm_conj] at hB
  exact hB

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_vertical_Y₂_local_envelope
#print axioms Nuttall.DeficitI.physical_density_integrable_conjugate_coefficients
#print axioms Nuttall.DeficitI.physical_lower_vertical_Y₂_local_envelope
