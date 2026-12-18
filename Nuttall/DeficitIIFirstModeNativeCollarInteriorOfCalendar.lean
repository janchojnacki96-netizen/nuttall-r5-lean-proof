import Nuttall.DeficitIIFirstModeExactNativeCollarChildProbe

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensEndpointAngles
open LensHorizontalOverlap LensPhysicalOrientation
noncomputable section
set_option autoImplicit false

theorem firstMode_actual_native_collar_interior_of_unmarked_height
    (G : D10ActualStoppedContour) (tip right : Bool)
    (i : Fin (d8StoppedArcParents G.E G.N G.R
      (.inl (tip,.inr (some (endpointLensUpper tip right))))).count)
    (s : ℝ) (marks : Set ℝ) :
    let k := endpointLensUpper tip right
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inl (tip,.inr (some k)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let P := (G.E tip).collar k
    (A.point 0).im ∈ marks → (A.point P.len).im ∈ marks →
    s ∈ A.support → (A.point s).im ∉ marks →
    s ∈ Ioo 0 P.len := by
  intro k j A P hLeft hRight hs hy
  have hsC : s ∈ Icc 0 P.len :=
    (firstMode_actual_native_collar_probes_eq_parent G tip right (fun _ => 1)
      (fun _ => d8StoppedLipParent_direction) i s hs).1
  exact ⟨lt_of_le_of_ne hsC.1 (fun e => hy (by rw [←e]; exact hLeft)),
    lt_of_le_of_ne hsC.2 (fun e => hy (by rw [e]; exact hRight))⟩

end
end Nuttall.DeficitII
