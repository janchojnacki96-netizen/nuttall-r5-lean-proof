import Nuttall.DeficitILensEndpointActualExit

namespace Nuttall.DeficitI
open Complex Set Metric LensEndpointAngles
open LensEndpointActualExit
noncomputable section

/-- The collar exit comparison used by the angular profile is the
original inverse-chart radial monotonicity, at the same radius and
for either actual oblique direction. -/
theorem actual_inverse_lensRay_radius_strictMono
    {A : ℂ} {L : ℂ → ℂ} {R S dlo dhi K c : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (upper : Bool) (hdhi : 0 < dhi) (h0 : 0 ≤ c) (hc : c ≤ S) :
    StrictMonoOn (fun r => ‖D.Z (lensRay upper r)-A‖) (Icc 0 c) := by
  let a := D.Z₁ 0
  let u := cauchyAiryLensDirection upper
  have hS : 0 ≤ S := h0.trans hc
  have ha : a ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hdhi).trans_le D.centerSpeedLower)
  have hu : ‖u‖ = 1 := cauchyAiryLensDirection_unit upper
  have Dair := cauchyLensRayData_of_chart hS ha hu D.zero
    (fun w hw => (D.first w hw).1) D.relativeFirst
  have hDir (t : ℝ) : u*(t:ℂ) = lensRay upper t :=
    LensEndpointActualExit.airyDirection_mul_eq_lensRay upper t
  have hm : StrictMonoOn (fun t : ℝ => ‖D.Z (u*(t:ℂ))-A‖) (Icc 0 S) := Dair.radius_strictMono
  intro t ht v hv htv
  have hlt := hm ⟨ht.1,ht.2.trans hc⟩ ⟨hv.1,hv.2.trans hc⟩ htv
  simpa only [hDir] using hlt

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_inverse_lensRay_radius_strictMono
