import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! Restrict just the target of a certified physical inverse, keeping
its three functions, the physical forward chart, and the physical
radius literally fixed. A small target for the support does not force
the larger inward flow to be reconstructed on that smaller domain. -/

noncomputable section

namespace Nuttall.DeficitI
open Metric

namespace PhysicalEndpointInverseCertificate

variable {A : ℂ} {L : ℂ → ℂ} {r s s' dlo dhi K : ℝ}

/-- The certificate on a smaller target disk has definitionally the
same inverse, tangent, acceleration, and forward chart. -/
def restrictTarget
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K) (hs : s' ≤ s) :
    PhysicalEndpointInverseCertificate A L r s' dlo dhi K where
  Z := D.Z
  Z₁ := D.Z₁
  Z₂ := D.Z₂
  zero := D.zero
  centerDerivative := D.centerDerivative
  centerSpeedLower := D.centerSpeedLower
  right := fun w hw => D.right w (closedBall_subset_closedBall hs hw)
  left := fun z hz hw => D.left z hz (closedBall_subset_closedBall hs hw)
  analytic := fun w hw => D.analytic w (closedBall_subset_closedBall hs hw)
  first := fun w hw => D.first w (closedBall_subset_closedBall hs hw)
  second := fun w hw => D.second w (closedBall_subset_closedBall hs hw)
  relativeFirst := fun w hw => D.relativeFirst w (closedBall_subset_closedBall hs hw)
  secondBound := fun w hw => D.secondBound w (closedBall_subset_closedBall hs hw)
  distortion := fun v hv w hw => D.distortion v (closedBall_subset_closedBall hs hv)
    w (closedBall_subset_closedBall hs hw)

theorem restrictTarget_coordinates
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K) (hs : s' ≤ s) :
    (D.restrictTarget hs).Z = D.Z ∧
    (D.restrictTarget hs).Z₁ = D.Z₁ ∧
    (D.restrictTarget hs).Z₂ = D.Z₂ :=
  ⟨rfl,rfl,rfl⟩

end PhysicalEndpointInverseCertificate

/-- Fix the smaller uniform target after the larger inward time T
is known. Every bound needed for the actual C44 depth is preserved. -/
theorem exists_physical_endpoint_nested_target
    {S₀ V my T rLift bmin : ℝ}
    (hS₀ : 0 < S₀) (hV : 0 < V) (hmy : 0 < my) (hT : 0 < T)
    (hLift : 0 < rLift) (hb : 0 < bmin) :
    ∃ depth > 0, ∃ S > 0,
      S < S₀ ∧ S ≤ T/2 ∧ V*S ≤ depth ∧ depth ≤ bmin ∧
        depth ≤ my*(T/2) ∧ depth ≤ rLift^2/(2*(1+V/my)) := by
  let dL := rLift^2/(2*(1+V/my))
  have hdL : 0 < dL := by dsimp [dL]; positivity
  let depth := min bmin (min (my*(T/2)) dL)
  have hd : 0 < depth := lt_min hb (lt_min (by positivity) hdL)
  let S := min (S₀/2) (min (T/2) (depth/(2*V)))
  have hS : 0 < S := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hSS : S ≤ S₀/2 := min_le_left _ _
  have hST : S ≤ T/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsD : S ≤ depth/(2*V) := (min_le_right _ _).trans (min_le_right _ _)
  have hvd := (le_div_iff₀ (show 0 < 2*V by positivity)).mp hsD
  exact ⟨depth,hd,S,hS,hSS.trans_lt (by linarith only [hS₀]),hST,
    by nlinarith only [hvd,hd],min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.restrictTarget
#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.restrictTarget_coordinates
#print axioms Nuttall.DeficitI.exists_physical_endpoint_nested_target
