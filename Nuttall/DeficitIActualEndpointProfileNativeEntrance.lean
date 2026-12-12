import Nuttall.DeficitIActualEndpointProfileOrdinaryNeighborhood
import Nuttall.DeficitILensEndpointActualExit

namespace Nuttall.DeficitI
open Complex Set LensPhysicalOrientation LensEndpointAngles
noncomputable section

/-- The two actual collar entrances used by the angular-equality
argument are already the two physical circle attachments of E.
The bound start≤C₁ρ is from the checked actual arclength cell
and its own exact stop, not a new radial margin. -/
theorem actual_endpoint_profile_native_entrance
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    {ρ : ℝ} (tip right : Bool) (hr : (E tip).ρ = ρ)
    {Z : ℂ → ℂ} (hZ : Z = (E tip).chart.Z)
    (hStop : ((E tip).collar (endpointLensUpper tip right)).stop = Q.C₁*ρ) :
    let side := endpointLensUpper tip right
    let s := ((E tip).collar side).start
    0 ≤ s ∧ s ≤ Q.C₁*ρ ∧ ‖Z (lensRay side s)-(E tip).chart.tip‖ = ρ := by
  intro side s
  let A := (E tip).collar side
  have hArcs : A.curveIndex 0∈Icc A.start A.stop :=
    A.curveIndex_mem ⟨le_rfl,A.finiteData.length_nonneg⟩
  have hRange : A.start≤A.stop := hArcs.1.trans hArcs.2
  have hE := A.circle_exit
  have hSide : A.side=side := (E tip).side side
  rw [hSide] at hE
  change ‖(E tip).chart.Z (cauchyAiryLensDirection side*(s:ℂ))-(E tip).chart.tip‖ = (E tip).ρ at hE
  rw [LensEndpointActualExit.airyDirection_mul_eq_lensRay,←hZ,hr] at hE
  exact ⟨A.start_pos.le,hRange.trans_eq hStop,hE⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_endpoint_profile_native_entrance
