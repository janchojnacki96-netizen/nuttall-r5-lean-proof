import Nuttall.DeficitIPhysicalTipRootSign

/-! The true outgoing vertical anchor can belong to the closure of a
sector rather than its open interior. A proved continuous root at the
anchor extends the IVT argument without crossing the physical cut. -/
namespace Nuttall.DeficitI

open Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot

theorem physicalTip_curvedRoot_sign_propagates_from_boundary
    {a b : ℝ} {χ : ℝ → ℝ} {U : Set ℂ} {C : ℂ → ℂ} {w₀ : ℂ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a) (hR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hU : IsPreconnected U) (hw₀ : w₀ ∈ closure U)
    (hOff : insert w₀ U ⊆ (curvedCut b χ)ᶜ)
    (hC : ContinuousOn C (insert w₀ U))
    (hCsq : ∀ w ∈ insert w₀ U, C w ^ 2 = (w-cartPoint a b)*(w-cartPoint a (-b)))
    (hAnchor : C w₀ = curvedRoot a b χ w₀) :
    ∀ w ∈ U, C w = curvedRoot a b χ w := by
  have hcl : insert w₀ U ⊆ closure U := by
    intro w hw
    rcases mem_insert_iff.mp hw with rfl | hm
    · exact hw₀
    · exact subset_closure hm
  have hIns : IsPreconnected (insert w₀ U) := hU.subset_closure (subset_insert _ _) hcl
  intro w hw
  exact physicalTip_curvedRoot_sign_propagates hb hχ hL hR hRight hIns hOff hC hCsq
    (mem_insert _ _) hAnchor w (mem_insert_of_mem _ hw)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalTip_curvedRoot_sign_propagates_from_boundary
