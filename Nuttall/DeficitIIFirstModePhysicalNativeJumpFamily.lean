import Nuttall.DeficitIIFirstModeActualNativeCircleBankJumpL2
import Nuttall.DeficitIIFirstModeRayFullSourceSequenceReceipt
import Nuttall.DeficitIIFirstModeEndpointWholeSourceBankReceipts

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LowerEndpointGraph LensPhysicalOrientation
open LensCommonCollar LensHorizontalOverlap SzegoLocalTubeBound RightStripBoundary LensEndpointActualLift
open scoped Matrix
noncomputable section
set_option autoImplicit false

/-- Single physical jump family on the literal native contour; the circle
orientation, outward ray radius, and actual arclength point are unchanged. -/
def firstModePhysicalNativeJumpFamily
    (G : D10ActualStoppedContour) (q : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (circle : Bool → ℝ)
    (j : D8StoppedArcIndex G.E G.N G.R) (s : ℝ) : D8JumpMatrix :=
  let w := (d10StoppedSource G.E G.N G.R j).point s
  let lip := firstModeLensDelta (q:ℝ) a b d χ w
    (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
  match j.1 with
  | Sum.inl (tip, Sum.inl _) =>
      firstModeStoppedCircleJump G q a b u h R lam d ε χ tip (decide (circle tip=1)) w - 1
  | Sum.inl (tip, Sum.inr none) =>
      firstModeVerticalDelta (q:ℝ) a b u h R lam d ε (sideSign tip) χ (ε^8+s)
  | Sum.inl (_, Sum.inr (some _)) => lip
  | Sum.inr _ => lip

theorem firstMode_physical_native_jump_family_ray
    (G : D10ActualStoppedContour) (q : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ)
    (circle : Bool → ℝ) (tip : Bool)
    (j : D8StoppedArcIndex G.E G.N G.R) (hParent : j.1 = Sum.inl (tip,Sum.inr none))
    (s : ℝ) :
    firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle j s =
      firstModeVerticalDelta (q:ℝ) a b u h R lam d ε (sideSign tip) χ (ε^8+s) := by
  simp only [firstModePhysicalNativeJumpFamily,hParent]

end
end Nuttall.DeficitII
