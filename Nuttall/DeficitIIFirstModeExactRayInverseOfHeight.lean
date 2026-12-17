import Nuttall.DeficitIIFirstModeActualSquareNativeRaySignedProbes

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.JumpAlgebra

open scoped Topology Matrix Interval BigOperators

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 3200000 in
/-- Any supported inverse of the native endpoint ray at height y is its
literal affine arclength parameter. Both endpoints retain the same radius. -/
theorem firstMode_native_ray_parameter_eq_of_physical_height
    (G : D10ActualStoppedContour) {a b ε : ℝ}
    (tip : Bool)
    (hTip : (G.E tip).chart.tip = cartPoint a (if tip then b else -b))
    (hRad : (G.E tip).ρ = ε^8)
    (hOut : (G.E tip).o = if tip then I else -I)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (hParent : src.1 = Sum.inl (tip,Sum.inr none))
    (s y : ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) src
    s ∈ A.support → (A.point s).im = y →
    s = if tip then y - b - ε^8 else -b - ε^8 - y := by
  intro A hs hY
  have hA : A = (G.E tip).analyticSource (Sum.inr none) := by
    change CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) src = _
    rcases src with ⟨parent,child⟩
    change parent = Sum.inl (tip,Sum.inr none) at hParent
    subst parent
    rfl
  have hs' : s ∈ (G.E tip).support (Sum.inr none) :=
    (G.E tip).analyticSource_support (Sum.inr none) ▸ (hA ▸ hs)
  have he : A.point s = (G.E tip).outRay s := by
    rw [hA]
    exact (G.E tip).analyticSource_point (Sum.inr none) hs'
  have hr : (G.E tip).outRay s =
      cartPoint a (if tip then b + (ε^8 + s) else -b - (ε^8 + s)) := by
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
    rw [hTip,hRad,hOut]
    cases tip <;> simp [cartPoint] <;> push_cast <;> ring
  change (A.point s).im = y at hY
  rw [he,hr,cartPoint_im] at hY
  cases tip <;> simp only [Bool.false_eq_true,if_false,if_true] at hY ⊢ <;> linarith

end
end Nuttall.DeficitII
