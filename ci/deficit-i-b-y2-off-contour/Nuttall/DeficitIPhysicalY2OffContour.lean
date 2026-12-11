import Nuttall.DeficitIPhysicalY2TipSplit
import Mathlib.Topology.Piecewise

/-! The completed graph joined to two upward tails is a continuous
proper height-graph. Off the actual contour the literal physical row
is integrable; no uniform off-bank distance is claimed. -/
namespace Nuttall.DeficitI

open Complex Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
noncomputable section

theorem physicalMomentPoint_continuous {a b : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a) :
    Continuous (physicalMomentPoint a b χ) := by
  have hlt : -b < b := by linarith
  have hMid : ContinuousOn (fun y => cartPoint (χ y) y) (Icc (-b) b) := by
    unfold cartPoint
    exact (Complex.continuous_ofReal.comp_continuousOn hχ).add
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  have hTail : Continuous (cartPoint a) := by
    unfold cartPoint
    fun_prop
  unfold physicalMomentPoint
  apply continuous_if
  · intro y hy
    change y ∈ frontier (Ioo (-b) b) at hy
    rw [frontier_Ioo hlt] at hy
    simp only [mem_insert_iff,mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [hends.1]
    · rw [hends.2]
  · change ContinuousOn (fun y => cartPoint (χ y) y) (closure (Ioo (-b) b))
    rw [closure_Ioo hlt.ne]
    exact hMid
  · exact hTail.continuousOn

theorem physicalMomentPoint_positive_clearance {a b : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a) {w : ℂ}
    (hOff : w ∉ range (physicalMomentPoint a b χ)) :
    ∃ δ > 0, ∀ y, δ ≤ ‖physicalMomentPoint a b χ y - w‖ := by
  let γ := physicalMomentPoint a b χ
  let S := Icc (w.im-1) (w.im+1)
  have hγ : Continuous γ := physicalMomentPoint_continuous hb hχ hends
  have hn : Continuous (fun y => ‖γ y - w‖) := (hγ.sub continuous_const).norm
  obtain ⟨δ,hδ,hgap⟩ := (show IsCompact S from isCompact_Icc).exists_forall_le'
    hn.continuousOn (a := 0) (fun y _ => norm_pos_iff.mpr (sub_ne_zero.mpr
      (fun he => hOff ⟨y, he⟩)))
  refine ⟨min δ 1, lt_min hδ (by norm_num), ?_⟩
  intro y
  by_cases hy : y ∈ S
  · exact (min_le_left _ _).trans (hgap y hy)
  · have hi := Complex.abs_im_le_norm (γ y - w)
    rw [Complex.sub_im,show (γ y).im = y from physicalMomentPoint_im a b χ y] at hi
    refine (min_le_right _ _).trans (le_trans ?_ hi)
    simp only [S,mem_Icc,not_and_or,not_le] at hy
    rcases hy with hy | hy
    · rw [abs_of_nonpos (by linarith : y - w.im ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ y - w.im)]
      linarith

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
  have hγ : Continuous γ := physicalMomentPoint_continuous hb hχ hends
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
