import Nuttall.DeficitIIFirstModeEndpointFrameAE
import Nuttall.DeficitID10NativeClosedInternalProbeAvoidance

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
noncomputable section

/-- A finite collection of excluded physical nodes does not remove
any measure from the interior of a literal native endpoint cell. -/
theorem firstMode_native_frame_arc_ae_regular_of_finite_contacts
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} (tip : Bool) (p : CauchyLensEndpointPiece)
    (k : Fin (d8StoppedArcParents E N R (Sum.inl (tip,p))).count) (J : Set ℂ) :
    let i : D8StoppedArcIndex E N R := ⟨Sum.inl (tip,p),k⟩
    let A := d10StoppedSource E N R i
    (A.closedSource ∩ J).Finite →
    ∀ᵐ s ∂volume.restrict A.support,
      s ∈ (E tip).interior p ∧ A.point s ∈ A.closedSource ∧ A.point s ∉ J := by
  intro i A hJ
  have hInj : InjOn A.point A.support :=
    (d8StoppedArcParents E N R i.1).injective i.2
  have hA := A.ae_closedSource_diff_finite_nodes hJ hInj
  have hInside := firstMode_native_frame_arc_ae_interior (E:=E) (N:=N) (R:=R) tip p k
  filter_upwards [hInside,hA] with s hI hx
  exact ⟨hI,hx.1,fun h => hx.2 ⟨hx.1,h⟩⟩

end
end Nuttall.DeficitII
