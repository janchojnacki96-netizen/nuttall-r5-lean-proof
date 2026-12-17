import Nuttall.DeficitICauchyActualInternalAirySectorInterfaces
import Nuttall.DeficitIActualAugmentedCrossFamilyEvents

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI CurvedRoot LensCommonCollar TruncatedDeformation
noncomputable section
set_option autoImplicit false

/-- All four actual sector interfaces are excluded at a regular native
height. The negative model ray uses the old-cut contact calendar, not
a fourth synthetic auxiliary ray. The other three use the exact B303R
contact families. This holds at the circle itself, not just inward. -/
theorem firstMode_native_regular_height_off_cut_and_sector_interfaces
    {A : ℂ} {Lc : ℂ→ℂ} {r S dl dh K C₁ ρ b : ℝ} {χ : ℝ→ℝ}
    (D : PhysicalEndpointInverseCertificate A Lc r S dl dh K)
    {native : Set ℂ} {marks : Set ℝ}
    (hCut : C₁*ρ ≤ S)
    (hAxis : ∀ t∈Icc 0 S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hOld : ∀ z∈native, z∈curvedCut b χ → z.im∈marks)
    (hAux : ∀ (k : Option Bool) z, z∈native →
      z∈d8InternalAiryUnitAxis D (actualInternalAiryDirection (actualAuxAiryDirection k)) C₁ ρ →
      z.im∈marks)
    {w : ℂ} (hw : w∈native) (hy : w.im∉marks) :
    w∉curvedCut b χ ∧ w∉d8InternalAirySectorInterfaces D C₁ ρ := by
  have hOff : w∉curvedCut b χ := fun hc => hy (hOld w hw hc)
  refine ⟨hOff,?_⟩
  intro hMem
  rcases hMem with (hPos|hNeg)|(hLeft|hRight)
  · exact hy (hAux none w hw hPos)
  · obtain ⟨t,ht,he⟩ := hNeg.1
    apply hOff
    rw [←he]
    simpa only [neg_one_mul] using hAxis t ⟨ht.1,ht.2.trans hCut⟩
  · rw [d8InternalAiryOblique_eq_unitAxis] at hLeft
    exact hy (hAux (some false) w hw hLeft)
  · rw [d8InternalAiryOblique_eq_unitAxis] at hRight
    exact hy (hAux (some true) w hw hRight)

end
end Nuttall.DeficitII
