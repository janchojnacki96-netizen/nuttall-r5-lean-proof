import Nuttall.DeficitICauchyActualNativeLipModelSupport
import Nuttall.DeficitIIFirstModeExactNativeParallelChildProbe

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation
open LensCommonCollar LensActualEndpointSupport LensHorizontalOverlap LensPhysicalOrientation LensEndpointAngles
noncomputable section
set_option autoImplicit false

/-- Pointwise radial model support on the literal refined child, so it
can be used on points returned by the square's height inverse. -/
theorem firstMode_actual_radial_child_point_mem_model_support
    (G : D10ActualStoppedContour) (tip right par : Bool)
    {ρ rEnd rExitL rExitU : ℝ} (stop : Bool → Bool → ℝ)
    {gL c gU : ℝ → ℝ} {l r u v : ℝ}
    (H : D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU l r u v)
    (hL : stop false right ≤ rEnd) (hU : stop true right ≤ rEnd)
    (i : Fin (G.R right (.inl (tip,par))).cells.count) (s : ℝ) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,par)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    s ∈ A.support →
    A.point s ∈ (G.E tip).chart.Z ''
      modelSupport ρ G.Q.c₁ G.Q.C₁ (if tip then rExitU else rExitL) rEnd (endpointLensUpper tip right) := by
  intro j A hs
  have hc : A.point s ∈ A.closedSource := subset_closure ⟨s,hs,rfl⟩
  have hp := ((G.R right (.inl (tip,par))).cells.source_subset_parent i) hc
  have h := d8StoppedLipLabelCarriers_radial_subset_modelSupport
    (rExitL:=rExitL) (rExitU:=rExitU) H hL hU tip par hp
  cases tip <;> simpa only [Bool.false_eq_true,if_false,if_true] using h

end
end Nuttall.DeficitII
