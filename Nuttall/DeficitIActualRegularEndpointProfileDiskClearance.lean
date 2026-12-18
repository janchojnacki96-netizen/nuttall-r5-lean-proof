import Nuttall.DeficitIActualEndpointProfileRegularHeightCutoffGuards
import Nuttall.DeficitICauchyActualStoppedHEndpointModelGerm

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation

/-- From the exact radial representation obtained on a regular collar,
turn or parallel row, the same original endpoint model has strict
own and opposite disk clearance. All scale/exit guards belong to the
same physical data, and are not inferred from the atlas label alone. -/
theorem actual_regular_endpoint_profile_strict_both_disk_clearance
    {Q : Scales} {A B : ℂ} {L F F₁ F₂ : ℂ→ℂ} {dlo dhi σ b ρ ρB rExit t : ℝ}
    (D : PhysicalEndpointInverseCertificate A L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ σ)
    (hρ : 0<ρ) (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁)
    (hCut : Q.C₁*ρ≤Q.S)
    (hTips : 2*b≤‖A-B‖) (hDepth : Q.V*Q.S≤b) (hρB : ρB<b)
    (side : Bool) (piece : Option Bool) :
    let l := actualEndpointProfileModelPoint ρ Q.c₁ Q.C₁ side piece t
    l∈closedBall (0:ℂ) Q.S →
    ‖l‖=t →
    (piece=none → rExit∈Icc 0 (Q.C₁*ρ) ∧
       ‖D.Z (lensRay side rExit)-A‖=ρ ∧ t∈Ioo rExit (Q.C₁*ρ)) →
    (piece≠none → Q.C₁*ρ≤t) →
    ρ<‖D.Z l-A‖ ∧ ρB<‖D.Z l-B‖ := by
  intro l hL hNorm hCollar hContinue
  refine ⟨?_,actual_model_endpoint_outside_opposite_disk C hTips hDepth hρB hL⟩
  cases piece with
  | none =>
    obtain ⟨hExit,hHit,ht⟩ := hCollar rfl
    exact actual_open_collar_outside_own_disk D side hdhi hC hρ hCut hExit hHit ht
  | some k =>
    exact actual_model_turn_parallel_outside_own_disk D hρ hdhi hC hL
      (by rw [hNorm]; exact hContinue (by simp))

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_regular_endpoint_profile_strict_both_disk_clearance
