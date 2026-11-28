import Nuttall.PhiOscillationComplementGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace Nuttall

open Complex Set Filter
open scoped Topology

/-- A fixed compact family of complementary angles that contains the
complements of both moving saddle windows whenever their centers move
by less than half the width. -/
def phiOscillationComplementAngles (δ : ℝ) : Set ℝ :=
  Icc (-Real.pi) Real.pi ∩
    ({θ | δ/2 ≤ |θ-Real.pi/2|} ∩ {θ | δ/2 ≤ |θ+Real.pi/2|})

theorem isCompact_phiOscillationComplementAngles (δ : ℝ) :
    IsCompact (phiOscillationComplementAngles δ) := by
  apply isCompact_Icc.inter_right
  exact (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le continuous_const (by fun_prop))

theorem phiOscillationComplementAngles_avoid {δ θ : ℝ} (hδ : 0 < δ)
    (hθ : θ ∈ phiOscillationComplementAngles δ) :
    let z := circleMap 0 (Real.pi/2) θ
    ¬(z.re = 0 ∧ (z.im = -(Real.pi/2) ∨ z.im = Real.pi/2)) := by
  dsimp only
  intro h
  have hr := h.1
  rw [circleMap_zero_re, mul_eq_zero] at hr
  have hcos : Real.cos θ = 0 := hr.resolve_left (by positivity)
  obtain ⟨j, hj⟩ := Real.cos_eq_zero_iff.mp hcos
  have h₁ : -1 ≤ j := by
    by_contra! hlt
    have hlt' : (j:ℝ) ≤ -2 := by exact_mod_cast (show j ≤ -2 by omega)
    have hm := mul_le_mul_of_nonneg_right (show 2*(j:ℝ)+1 ≤ -3 by linarith) Real.pi_pos.le
    linarith only [hj, hm, (show -Real.pi ≤ θ from hθ.1.1), Real.pi_pos]
  have h₂ : j ≤ 0 := by
    by_contra! hgt
    have hgt' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hm := mul_le_mul_of_nonneg_right (show 3 ≤ 2*(j:ℝ)+1 by linarith) Real.pi_pos.le
    linarith only [hj, hm, (show θ ≤ Real.pi from hθ.1.2), Real.pi_pos]
  have hj' : j = -1 ∨ j = 0 := by omega
  rcases hj' with rfl | rfl
  · have hminus : θ = -Real.pi/2 := by push_cast at hj; linarith
    have hdist := hθ.2.2
    change δ/2 ≤ |θ+Real.pi/2| at hdist
    rw [hminus, neg_div, neg_add_cancel, abs_zero] at hdist
    linarith
  · have hplus : θ = Real.pi/2 := by push_cast at hj; linarith
    have hdist := hθ.2.1
    change δ/2 ≤ |θ-Real.pi/2| at hdist
    rw [hplus, sub_self, abs_zero] at hdist
    linarith

theorem phiOscillation_movingComplement_subset {δ β : ℝ}
    (hβ : |β-Real.pi/2| ≤ δ/2) :
    Icc (-Real.pi) Real.pi \ (Icc (β-δ) (β+δ) ∪ Icc (-(β+δ)) (-(β-δ))) ⊆
      phiOscillationComplementAngles δ := by
  rintro θ ⟨hθ, hnot⟩
  refine ⟨hθ, ?_, ?_⟩
  · change δ/2 ≤ |θ-Real.pi/2|
    apply le_of_not_gt
    intro h
    apply hnot
    left
    have h₁ := abs_le.mp hβ
    have h₂ := abs_le.mp h.le
    exact ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩
  · change δ/2 ≤ |θ+Real.pi/2|
    apply le_of_not_gt
    intro h
    apply hnot
    right
    have h₁ := abs_le.mp hβ
    have h₂ := abs_le.mp h.le
    exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

#print axioms isCompact_phiOscillationComplementAngles
#print axioms phiOscillationComplementAngles_avoid
#print axioms phiOscillation_movingComplement_subset

end Nuttall
