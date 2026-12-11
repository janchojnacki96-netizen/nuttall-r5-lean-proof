import Nuttall.DeficitIPhysicalY2TipSplit
import Nuttall.DeficitIPhysicalMomentSourceGeometry
import Mathlib.Topology.Piecewise

/-! The completed graph joined to two upward tails is a continuous
proper height-graph. Off the actual contour the literal physical row
is integrable; no uniform off-bank distance is claimed. -/
namespace Nuttall.DeficitI

open Complex Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
noncomputable section

theorem physicalMomentPoint_positive_clearance {a b : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a) {w : ℂ}
    (hOff : w ∉ range (physicalMomentPoint a b χ)) :
    ∃ δ > 0, ∀ y, δ ≤ ‖physicalMomentPoint a b χ y - w‖ :=
  physicalMomentPoint_gap_off_range hχ hends hOff

/-- Actual off-contour integrability for the same globally upward row split
at the tips. The clearance is allowed to depend on w. -/
theorem physicalY2_integrable_off_contour {a b : ℝ} {χ χ' : ℝ → ℝ}
    {P : Polynomial ℂ} {ω : ℂ → ℂ} (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a)
    (hg : Integrable (physicalMomentDensity a b χ χ' P ω)) {w : ℂ}
    (hOff : w ∉ range (physicalMomentPoint a b χ)) :
    Integrable (fun y => physicalMomentDensity a b χ χ' P ω y /
      (physicalMomentPoint a b χ y - w)) := by
  let γ := physicalMomentPoint a b χ
  let g := physicalMomentDensity a b χ χ' P ω
  obtain ⟨δ,hδ,hgap⟩ := physicalMomentPoint_positive_clearance hb hχ hends hOff
  have hγ : Continuous γ := physicalMomentPoint_continuous hχ hends
  have hinv : Continuous (fun y => (γ y - w)⁻¹) :=
    continuous_iff_continuousAt.mpr fun y =>
      ((hγ.sub continuous_const).continuousAt).inv₀
        (sub_ne_zero.mpr (fun he => hOff ⟨y, he⟩))
  have hm : AEStronglyMeasurable (fun y => g y / (γ y - w)) volume := by
    simp_rw [div_eq_mul_inv]
    change AEStronglyMeasurable (physicalMomentDensity a b χ χ' P ω *
      fun y => (γ y - w)⁻¹) volume
    exact hg.aestronglyMeasurable.mul hinv.aestronglyMeasurable
  refine (hg.norm.const_mul δ⁻¹).mono' hm ?_
  apply Filter.Eventually.of_forall
  intro y
  rw [norm_div]
  calc
    ‖g y‖ / ‖γ y - w‖ ≤ ‖g y‖ / δ :=
      div_le_div_of_nonneg_left (norm_nonneg _) hδ (hgap y)
    _ = δ⁻¹ * ‖g y‖ := by rw [div_eq_mul_inv,mul_comm]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalMomentPoint_continuous
#print axioms Nuttall.DeficitI.physicalMomentPoint_positive_clearance
#print axioms Nuttall.DeficitI.physicalY2_integrable_off_contour
