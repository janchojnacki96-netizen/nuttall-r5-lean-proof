import Nuttall.DeficitICauchyNativeExteriorRaySequence
import Nuttall.DeficitIPhysicalVerticalOuterBound

/-! The already proven B44b vertical Δ is strongly measurable at
the exact native s+ρ arclength parameter. No row or level swap. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory
open OuterLog SzegoLocalTubeBound SzegoPhysicalTube
open PhysicalVerticalOuterBound PhysicalVerticalJumpBound

set_option autoImplicit false

set_option maxHeartbeats 700000 in
theorem d8ActualNativeVerticalDelta_aestronglyMeasurable
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (N : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement N)
    (tip : Bool)
    {a b u h T lam ε d q ρ Xr L η B G : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (hu : 0 < u) (hρ : 0 < ρ) (hd : 0 < d) (hda : 128 ≤ d*a) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
      (d8NativeExteriorRayIndex E N R tip)
    let σ := physicalMellinBankSign tip
    AEStronglyMeasurable
      (fun s : ℝ => physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h T lam ε σ d q (s+ρ))
      (volume.restrict A.support) := by
  intro A σ
  have hSupport : A.support=Ioi (0:ℝ) := rfl
  have hσ : σ=1 ∨ σ= -1 := by
    cases tip <;> simp [σ,physicalMellinBankSign]
  rw [hSupport]
  have hM := actualVerticalDelta_aestronglyMeasurable
    (q:=q) (R:=T) (h:=h) (lam:=lam) (ε:=ε) D hu hσ hρ hd hda
  exact hM.comp_quasiMeasurePreserving (d8NativeExteriorRay_shift_measurePreserving ρ).quasiMeasurePreserving

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualNativeVerticalDelta_aestronglyMeasurable
