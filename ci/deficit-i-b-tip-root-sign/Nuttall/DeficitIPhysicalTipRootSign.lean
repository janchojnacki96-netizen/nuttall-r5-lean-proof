import Nuttall.DeficitIPhysicalTipCurvedRootLift
import Mathlib.Topology.Order.IntermediateValue

/-! Identify the sign of any genuinely continuous chart-root candidate
on a connected component off the physical cut, from one exact anchor.
No extension across K and no Airy sector label is assumed here. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
noncomputable section

theorem physicalTip_curvedRoot_sign_propagates
    {a b : ℝ} {χ : ℝ → ℝ} {U : Set ℂ} {C : ℂ → ℂ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a) (hR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hU : IsPreconnected U) (hOff : U ⊆ (curvedCut b χ)ᶜ)
    (hC : ContinuousOn C U)
    (hCsq : ∀ w ∈ U, C w ^ 2 = (w-cartPoint a b)*(w-cartPoint a (-b)))
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) (hAnchor : C w₀ = curvedRoot a b χ w₀) :
    ∀ w ∈ U, C w = curvedRoot a b χ w := by
  let T := curvedRoot a b χ
  have hPlus : cartPoint a b ∈ curvedCut b χ := by
    change (cartPoint a b).im ∈ Icc (-b) b ∧ (cartPoint a b).re = χ (cartPoint a b).im
    simp only [cartPoint_im,cartPoint_re,hR,mem_Icc,le_rfl,and_true]
    linarith
  have hMinus : cartPoint a (-b) ∈ curvedCut b χ := by
    change (cartPoint a (-b)).im ∈ Icc (-b) b ∧
      (cartPoint a (-b)).re = χ (cartPoint a (-b)).im
    simp only [cartPoint_im,cartPoint_re,hL,mem_Icc,le_rfl,true_and,and_true]
    linarith
  have hneP (w : ℂ) (hw : w ∈ U) : w ≠ cartPoint a b := fun he =>
    (hOff hw : w ∉ curvedCut b χ) (he.symm ▸ hPlus)
  have hneM (w : ℂ) (hw : w ∈ U) : w ≠ cartPoint a (-b) := fun he =>
    (hOff hw : w ∉ curvedCut b χ) (he.symm ▸ hMinus)
  have hT₀ (w : ℂ) (hw : w ∈ U) : T w ≠ 0 := curvedRoot_ne_zero (hneM w hw)
  have hT : ContinuousOn T U := fun w hw =>
    ((curvedRoot_holomorphic hb hχ hL hR hRight) w (hOff hw)).continuousAt.continuousWithinAt
  have hEither (w : ℂ) (hw : w ∈ U) : C w = T w ∨ C w = -T w := by
    have hTsq : T w ^2 = (w-cartPoint a b)*(w-cartPoint a (-b)) :=
      curvedRoot_square (hneP w hw) (hneM w hw)
    have hz : (C w-T w)*(C w+T w) = 0 := by linear_combination (hCsq w hw) - hTsq
    exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  let f : ℂ → ℝ := fun w => (C w/T w).re
  have hf : ContinuousOn f U :=
    Complex.continuous_re.comp_continuousOn (hC.div hT hT₀)
  have hpos (w : ℂ) (hw : w ∈ U) (he : C w = T w) : f w = 1 := by
    change (C w/T w).re = _
    rw [he,div_self (hT₀ w hw),Complex.one_re]
  have hneg (w : ℂ) (hw : w ∈ U) (he : C w = -T w) : f w = -1 := by
    change (C w/T w).re = _
    rw [he,neg_div,div_self (hT₀ w hw),Complex.neg_re,Complex.one_re]
  intro w hw
  rcases hEither w hw with he | he
  · exact he
  have hZero : (0:ℝ) ∈ Icc (f w) (f w₀) := by
    rw [hneg w hw he,hpos w₀ hw₀ hAnchor]
    norm_num
  obtain ⟨v,hv,hv0⟩ := hU.intermediate_value hw hw₀ hf hZero
  rcases hEither v hv with hvP | hvM
  · rw [hpos v hv hvP] at hv0
    norm_num at hv0
  · rw [hneg v hv hvM] at hv0
    norm_num at hv0

/-- This connects a chart lift directly to the physical phase on a
whole supported region once its exact root sign at the anchor is checked. -/
theorem physicalTip_chartPhase_on_anchored_component
    {a b u h R lam ε : ℝ} {χ : ℝ → ℝ} {U : Set ℂ}
    {A c B₀ : ℂ} {v : ℂ → ℂ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a) (hR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hU : IsPreconnected U) (hOff : U ⊆ (curvedCut b χ)ᶜ)
    (hChart : ContinuousOn (fun w => v w*rootFactor c B₀ (w-A)) U)
    (hV : ∀ w ∈ U, v w ^ 2 = w-A)
    (hSquare : ∀ w ∈ U, (v w*rootFactor c B₀ (w-A))^2 =
      (w-cartPoint a b)*(w-cartPoint a (-b)))
    {w₀ : ℂ} (hw₀ : w₀ ∈ U)
    (hAnchor : v w₀*rootFactor c B₀ (w₀-A) = curvedRoot a b χ w₀) :
    ∀ w ∈ U, physicalLocalPhase a u h R lam ε A c B₀ (v w) =
      phaseWithRoot a u h R lam ε w (curvedRoot a b χ w) := by
  intro w hw
  have hm : v w*rootFactor c B₀ (w-A) = curvedRoot a b χ w :=
    physicalTip_curvedRoot_sign_propagates hb hχ hL hR hRight hU hOff hChart hSquare
      hw₀ hAnchor w hw
  rw [physicalLocalPhase_eq_phaseWithRoot_at_lift (hV w hw),hm]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalTip_curvedRoot_sign_propagates
#print axioms Nuttall.DeficitI.physicalTip_chartPhase_on_anchored_component
