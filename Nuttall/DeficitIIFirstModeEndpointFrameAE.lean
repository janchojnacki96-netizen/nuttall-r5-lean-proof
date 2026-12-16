import Nuttall.DeficitID10NativeBoundaryData

namespace Nuttall.DeficitII
open Complex Set MeasureTheory Nuttall.DeficitI
noncomputable section

/-- The native refinement does not assign boundary mass to the
endpoints of a frame cell. This uses the literal refinement measure
for circles, rays and collars rather than a reparametrized measure. -/
theorem firstMode_native_frame_arc_ae_interior
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} (tip : Bool) (p : CauchyLensEndpointPiece)
    (k : Fin (d8StoppedArcParents E N R (Sum.inl (tip,p))).count) :
    let i : D8StoppedArcIndex E N R := ⟨Sum.inl (tip,p),k⟩
    ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      s ∈ (E tip).interior p := by
  intro i
  have hS : (d10StoppedSource E N R i).support=(E tip).support p :=
    (E tip).analyticSource_support p
  rw [hS,← (E tip).interior_restrict_eq p]
  exact ae_restrict_mem (μ:=volume) ((E tip).interior_measurable p)

end
end Nuttall.DeficitII
