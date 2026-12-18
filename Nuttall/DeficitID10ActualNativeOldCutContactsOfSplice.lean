import Nuttall.DeficitID10ActualNativeOldCutContacts
import Nuttall.DeficitICauchyActualMiddlePhysicalDisplacement

namespace Nuttall.DeficitI

open Complex Set LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap CurvedRoot
open RightStripBoundary RightStripGlobalGraph TruncatedDeformation LensActualEndpointSupport LensEndpointActualLift

noncomputable section
set_option autoImplicit false

/-- Both actual splice rails stay on their signed side of the old cut, including
their endpoints. No ordering between the two splice windows is required. -/
theorem D10ActualNativeGeometry.native_bank_disjoint_old_cut_of_splice_displacement
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : ρ ∈ Ioc 0 Q.ρmax) :
    ∀ bank, Disjoint (d8StoppedNativeBankCarrier J.contour.E J.N bank)
      (curvedCut (p 1) (supportCut p X)) := by
  have hM : 0 < Q.M := by unfold Scales.M; positivity [Q.U_pos,Q.μ_pos]
  have hPos : 0 < min (Q.c₁/Q.M) 1 * ρ :=
    mul_pos (lt_min (div_pos Q.c₁_pos hM) zero_lt_one) hρ.1
  have h := d8ActualFixedWindow_splice_signed_displacements (J.frame true).C (J.frame false).C
    (J.frame false).axisGraph (J.frame true).axisGraph hρ
  apply J.native_bank_disjoint_old_cut hρ.1
  · intro bank y hy he
    have hL := ((h bank).1 y hy).1
    change min (Q.c₁/Q.M) 1 * ρ ≤
      sideSign bank * (d10NativeLowerGraph Q (fun tip => (J.frame tip).D.Z) ρ
        (supportCut p X) bank y - supportCut p X y) at hL
    rw [he,sub_self,mul_zero] at hL
    exact (not_le_of_gt hPos) hL
  · intro bank y hy he
    have hU := ((h bank).2 y hy).1
    change min (Q.c₁/Q.M) 1 * ρ ≤
      sideSign bank * (d10NativeUpperGraph Q (fun tip => (J.frame tip).D.Z) ρ
        (supportCut p X) bank y - supportCut p X y) at hU
    rw [he,sub_self,mul_zero] at hU
    exact (not_le_of_gt hPos) hU

theorem exists_actual_native_old_cut_contact_radius_of_splice_displacement
    (C E₀ : ℝ) (hE₀ : 0≤E₀) :
    ∃ η>0, ∀ {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
      {p : PhaseParameterVector} {circle : Bool→ℝ},
    p∈saddleParamDomain C E₀ → RightAnchor C E₀ X →
    ∀ (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle),
      ρ ∈ Ioc 0 Q.ρmax → ρ≤η →
      let E := J.contour.E
      let χ := supportCut p X
      ∀ i : D8StoppedArcIndex E J.N J.R,
        ((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E J.N J.R) i).closedSource ∩
          curvedCut (p 1) χ).Finite := by
  obtain ⟨η,hη,hF⟩ := exists_actualStoppedArc_curvedCut_finite_contacts C E₀ hE₀
  refine ⟨η,hη,?_⟩
  intro Q dlo dhi X ρ R₀ speed count p circle hp hX J hρ hCap E χ
  exact hF p X hp hX E (fun t => (J.frame t).center) J.contour.hOut
    (fun t => (J.frame t).radius.trans_le hCap) J.N J.R
    (J.native_bank_disjoint_old_cut_of_splice_displacement hρ)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.native_bank_disjoint_old_cut_of_splice_displacement

#print axioms Nuttall.DeficitI.exists_actual_native_old_cut_contact_radius_of_splice_displacement
