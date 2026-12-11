import Nuttall.DeficitIActualRegularNodeRadiusBankFlux
import Nuttall.DeficitIActualRegularNodeSmallCircleContacts
import Nuttall.DeficitIActualCircleExcisionReferenceContacts

namespace Nuttall.DeficitI
open Complex Set Metric Filter MeasureTheory TruncatedDeformation
open scoped Topology
noncomputable section

/-- Every actual regular original-source point has small-circle
finite-angle exclusions for both its original source and the Airy
reference boundary. The latter center is the true physical one. -/
theorem actual_regular_source_node_has_finite_excision_angles
    {a b ρ : ℝ} {χ : ℝ → ℝ} {z₀ A : ℂ}
    (hb : 0 < b) (hRef : z₀ ≠ A)
    (hSrc : z₀ ∈ range (physicalMomentPoint a b χ))
    (hUpper : z₀ ≠ cartPoint a b) (hLower : z₀ ≠ cartPoint a (-b))
    (hDiff : ∀ y ∈ Ioo (-b) b, DifferentiableAt ℝ χ y)
    (hCont : ContinuousOn (deriv χ) (Ioo (-b) b)) :
    ∃ s > 0, ∀ r ∈ Ioo 0 s,
      (Ico 0 (2*Real.pi) ∩ (cauchyCirclePoint z₀ 1 r) ⁻¹'
        (range (physicalMomentPoint a b χ) ∪ sphere A ρ)).Finite := by
  obtain ⟨c,hc0⟩ := hSrc
  have hFin : ∃ s > 0, ∀ r ∈ Ioo 0 s,
      (range (physicalMomentPoint a b χ) ∩ sphere z₀ r).Finite := by
    by_cases hc : c ∈ Ioo (-b) b
    · have h0 : cartPoint (χ c) c=z₀ := by
        simpa only [physicalMomentPoint,if_pos hc] using hc0
      rw [← h0]
      exact actual_cut_regular_node_small_circle_finite_source hc hDiff hCont
    · have h0 : cartPoint a c=z₀ := by
        simpa only [physicalMomentPoint,if_neg hc] using hc0
      have h1 : c ≠ -b := fun he => hLower (by rw [← h0,he])
      have h2 : c ≠ b := fun he => hUpper (by rw [← h0,he])
      have hOut : c < -b ∨ b < c := by
        rcases lt_or_gt_of_ne h1 with hl|hl
        · exact Or.inl hl
        · rcases lt_or_gt_of_ne h2 with hr|hr
          · exact (hc ⟨hl,hr⟩).elim
          · exact Or.inr hr
      rw [← h0]
      exact actual_vertical_regular_node_small_circle_finite_source hb hOut
  obtain ⟨s,hs,hh⟩ := hFin
  exact ⟨s,hs,fun r hr => actual_regular_node_finite_bad_angles hr.1
    (hh r hr) (actual_circle_excisions_finite_reference_contacts hRef.symm ρ r)⟩

/-- At each good excision angle the true bank selector is locally
constant as a choice of bank (the bank value itself can vary).
The radial test is in physical coordinates and the actual original
source exclusion remains true in that ordinary angular neighborhood. -/
theorem actual_regular_node_bank_eventually_correct_side
    {E : Type*} [Zero E] {a b ρ r θ₀ : ℝ} {χ : ℝ → ℝ}
    {z₀ A : ℂ} (Hi Ho : ℂ → E)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a) :
    let S := range (physicalMomentPoint a b χ)
    let γ := cauchyCirclePoint z₀ 1 r
    γ θ₀ ∉ S → ‖γ θ₀-A‖ ≠ ρ →
    ((‖γ θ₀-A‖ < ρ ∧ ∀ᶠ θ in 𝓝 θ₀, γ θ ∉ S ∧ ‖γ θ-A‖ < ρ ∧
      actualRegularNodeBank S A ρ Hi Ho (γ θ)=Hi (γ θ)) ∨
     (ρ < ‖γ θ₀-A‖ ∧ ∀ᶠ θ in 𝓝 θ₀, γ θ ∉ S ∧ ρ < ‖γ θ-A‖ ∧
      actualRegularNodeBank S A ρ Hi Ho (γ θ)=Ho (γ θ))) := by
  intro S γ hoff hρ
  have hg : Continuous γ := by
    unfold γ cauchyCirclePoint circleMap
    fun_prop
  have hC : ContinuousAt (fun θ => ‖γ θ-A‖) θ₀ :=
    (hg.continuousAt.sub continuousAt_const).norm
  have hS : ∀ᶠ θ in 𝓝 θ₀, γ θ ∉ S :=
    hg.continuousAt.tendsto.eventually
      ((physicalMomentPoint_isClosed_range hχ hEnds).isOpen_compl.mem_nhds hoff)
  rcases lt_or_gt_of_ne hρ with hI|hO
  · left
    refine ⟨hI,?_⟩
    filter_upwards [hS,hC.eventually (Iio_mem_nhds hI)] with θ hSθ hIθ
    exact ⟨hSθ,hIθ,(actualRegularNodeBank_eq_inner_outer Hi Ho hSθ).1 hIθ⟩
  · right
    refine ⟨hO,?_⟩
    filter_upwards [hS,hC.eventually (Ioi_mem_nhds hO)] with θ hSθ hOθ
    exact ⟨hSθ,hOθ,(actualRegularNodeBank_eq_inner_outer Hi Ho hSθ).2 hOθ⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_regular_source_node_has_finite_excision_angles
#print axioms Nuttall.DeficitI.actual_regular_node_bank_eventually_correct_side
