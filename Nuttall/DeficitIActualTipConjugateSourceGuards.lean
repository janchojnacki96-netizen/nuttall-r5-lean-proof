import Nuttall.DeficitIPhysicalMomentSourceGeometry
import Nuttall.DeficitIPhysicalMomentDensityReflection

namespace Nuttall.DeficitI
open Complex Metric Set TruncatedDeformation CurvedRoot
open scoped ComplexConjugate

/-- Both actual tip anchors belong to the cut (and hence the original
source), and conjugation preserves the source complement. These are the
precise off-source guards for using the upper Airy factors at a lower tip. -/
theorem actual_tip_and_conjugate_original_source_guards
    {a b : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hends : χ (-b)=a ∧ χ b=a)
    (he : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (tip : Bool) {w : ℂ} (hOff : w ∉ range (physicalMomentPoint a b χ)) :
    let A := cartPoint a (if tip then b else -b)
    let wM := if tip then w else conj w
    A ∈ curvedCut b χ ∧ cartPoint a b ∈ curvedCut b χ ∧
      w ∉ curvedCut b χ ∧ wM ∉ curvedCut b χ ∧
      w ≠ cartPoint a b ∧ w ≠ cartPoint a (-b) ∧
      wM ≠ cartPoint a b ∧ wM ≠ cartPoint a (-b) ∧
      ‖wM-cartPoint a b‖ = ‖w-A‖ := by
  intro A wM
  have hN : -b ≤ b := by linarith only [hb]
  have hKp : cartPoint a b ∈ curvedCut b χ := by simp [curvedCut,hends.2,hN]
  have hKm : cartPoint a (-b) ∈ curvedCut b χ := by simp [curvedCut,hends.1,hN]
  have hA : A ∈ curvedCut b χ := by cases tip <;> assumption
  have hOffM : wM ∉ range (physicalMomentPoint a b χ) := by
    cases tip
    · rintro ⟨s,hs⟩
      change physicalMomentPoint a b χ s = conj w at hs
      apply hOff
      refine ⟨-s,?_⟩
      rw [physicalMomentPoint_height_reflection he,hs,Complex.conj_conj]
    · exact hOff
  have hC {z : ℂ} (hz : z ∉ range (physicalMomentPoint a b χ)) :
      z ∉ curvedCut b χ := by
    intro h
    apply hz
    rw [physicalMomentPoint_range_eq hends]
    exact Or.inl h
  have hwK := hC hOff
  have hwMK := hC hOffM
  refine ⟨hA,hKp,hwK,hwMK,?_,?_,?_,?_,?_⟩
  · exact fun h => hwK (h.symm ▸ hKp)
  · exact fun h => hwK (h.symm ▸ hKm)
  · exact fun h => hwMK (h.symm ▸ hKp)
  · exact fun h => hwMK (h.symm ▸ hKm)
  · cases tip
    · change ‖conj w-cartPoint a b‖ = ‖w-cartPoint a (-b)‖
      have hconj : conj (cartPoint a (-b)) = cartPoint a b := by
        apply Complex.ext <;> simp [cartPoint_re,cartPoint_im]
      rw [← hconj, ← map_sub,Complex.norm_conj]
    · rfl

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_tip_and_conjugate_original_source_guards
