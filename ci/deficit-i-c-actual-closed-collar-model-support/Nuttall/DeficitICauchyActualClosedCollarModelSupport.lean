import Nuttall.DeficitICauchyActualNativeLipModelSupport

/-! The closed native collar lip image belongs to the *same* physical
model support as the quantitative jump. This includes the true
first-exit endpoints, which a parameter-a.e. statement would not
by itself cover. No new endpoints, charts or stops are chosen. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensActualEndpointSupport

set_option autoImplicit false

theorem d8ActualClosedCollar_subset_same_modelSupport
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (Z : Bool → ℂ→ℂ) (ρ : ℝ) (rExit : Bool → Bool → ℝ)
    (hRay : ∀ tip j t, (E tip).chart.point j t=Z tip (lensRay j t))
    (hStart : ∀ tip j, ((E tip).collar j).start=rExit tip j)
    (hStop : ∀ tip j, ((E tip).collar j).stop=Q.C₁*ρ)
    (tip right : Bool) :
    let j := endpointLensUpper tip right
    ((E tip).analyticSource (.inr (some j))).closedSource ⊆
      Z tip '' modelSupport ρ Q.c₁ Q.C₁ (rExit tip j) Q.upper j := by
  intro j z hz
  rw [(E tip).collar_closedSource j,hStart,hStop] at hz
  obtain ⟨t,ht,hEq⟩ := hz
  exact ⟨lensRay j t,Or.inl (Or.inl ⟨t,ht,rfl⟩),(hRay tip j t).symm.trans hEq⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualClosedCollar_subset_same_modelSupport
