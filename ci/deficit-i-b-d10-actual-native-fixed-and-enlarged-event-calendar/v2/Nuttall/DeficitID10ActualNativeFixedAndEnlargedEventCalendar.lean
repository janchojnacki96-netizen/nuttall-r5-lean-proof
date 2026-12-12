import Nuttall.DeficitID10ActualNativeAuxiliaryContacts
import Nuttall.DeficitID10ActualNativeBankRadiusLower
import Nuttall.DeficitID10ActualNativeAndOldCutContactMarks
import Nuttall.DeficitIActualFixedAugmentedPhysicalEventMarks
import Nuttall.DeficitIActualEndpointEnlargedFixedEventMarks

namespace Nuttall.DeficitI

open Complex Set Metric TruncatedDeformation CurvedRoot LensCommonCollar
open LensActualEndpointSupport RightStripBoundary RightStripGlobalGraph

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4000000 in
/-- One same-native calendar, chosen before any square or coefficient.
The explicit localized inputs are the original cut/axis identification,
outward-old-vertical angular exclusion, and stationary data. No
inter-family contact or pairwise-disjointness premise is retained. -/
theorem exists_actual_native_fixed_and_enlarged_event_calendar
    (C₀ E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∃ η > 0, ∀ {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
      {p : PhaseParameterVector} {circle : Bool → ℝ},
    p ∈ saddleParamDomain C₀ E₀ → RightAnchor C₀ E₀ X →
    ∀ (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle),
      ρ ∈ Ioc 0 (d8OperatorRhoMax Q) → ρ ≤ η →
      0 < dhi → 2*Q.c₁ ≤ Q.C₁ → 2*dhi ≤ Q.C₁ → Q.V*Q.S ≤ p 1 →
    let E := J.contour.E
    let D := fun tip => (J.frame tip).D
    let χ := LensEndpointActualLift.supportCut p X
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E J.N J.R)
    let C := d8AugmentedHeightParentCarrier E J.N J.R D Q.C₁ (p 1) χ
    let aux := fun j : Bool×Option Bool => d8InternalAiryUnitAxis (D j.1)
      (actualInternalAiryDirection (actualAuxAiryDirection j.2)) Q.C₁ (E j.1).ρ
    let stop := fun (tip bank : Bool) => if tip then J.stopU bank else J.stopL bank
    (∀ (tip k : Bool), ∃ t : ℝ,
      t ∈ Ioo (-(E tip).chart.R) (E tip).chart.R ∧ ((E tip).chart.velocity k t).im ≠ 0) →
    (∀ tip : Bool, curvedCut (p 1) χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) Q.C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ) →
    (∀ tip : Bool, ∀ t ∈ Ioc 0 (E tip).ρ,
      (E tip).chart.tip+(E tip).o*(t:ℂ) ∉ d8InternalAirySectorInterfaces (D tip) Q.C₁ (E tip).ρ) →
    ∀ S : D8StoppedArcIndex E J.N J.R → Set ℝ, (∀ j, (S j).Finite) →
    (∀ j s, s ∈ (A j).support → ((A j).tangent s).im=0 → ((A j).point s).im ∈ S j) →
    ∃ (exit : Bool → Option Bool → ℝ) (marks₀ : Finset ℝ),
    let H : Set ℝ := marks₀
    (0∈H ∧ -(p 1)∈H ∧ (p 1)∈H) ∧
    (∀ tip, ((E tip).outRay 0).im∈H) ∧
    (∀ tip, (E tip).chart.tip.im-(E tip).ρ∈H ∧ (E tip).chart.tip.im+(E tip).ρ∈H) ∧
    (∀ tip, let E₀ := E tip
      (if tip then E₀.chart.tip.im else E₀.chart.tip.im-E₀.ρ)∈H ∧
      (if tip then E₀.chart.tip.im+E₀.ρ else E₀.chart.tip.im)∈H) ∧
    (∀ j, ((A j).point 0).im∈H ∧
      ((A j).point (d8StoppedNativeHeightEndpoint E J.N J.R j)).im∈H) ∧
    (∀ j s, s∈(A j).support → ((A j).tangent s).im=0 → ((A j).point s).im∈H) ∧
    (∀ p q, p≠q → ∀ z∈C p∩C q, z.im∈H) ∧
    (∀ tip k,
      let u := actualInternalAiryDirection (actualAuxAiryDirection k)
      let P := fun t : ℝ => (D tip).Z (u*(t:ℂ))
      let g := fun t : ℝ => (P t).im
      let e := exit tip k
      e∈Ioo 0 (Q.C₁*(E tip).ρ) ∧
      d8InternalAiryUnitAxis (D tip) u Q.C₁ (E tip).ρ = P '' Icc 0 e ∧
      g 0∈H ∧ g e∈H ∧ (∀ t∈Icc 0 e, deriv g t = 0 → g t∈H)) ∧
    ∃ marks : Finset ℝ,
      H ⊆ (marks : Set ℝ) ∧
      actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁ stop ⊆ (marks : Set ℝ) ∧
      (∀ tip, d8ActualStoppedLensSeam E Q tip ∈ (marks : Set ℝ)) ∧
      (∀ i j z, z ∈ (A i).closedSource → (z ∈ curvedCut (p 1) χ ∨ z ∈ aux j) →
        z.im ∈ (marks : Set ℝ)) ∧
      (∀ j z, z ∈ curvedCut (p 1) χ → z ∈ aux j → z.im ∈ (marks : Set ℝ)) ∧
      (∀ j tip z, z ∈ aux j → z ∈ actualOriginalVerticalDiskPiece E tip →
        z.im ∈ (marks : Set ℝ)) := by
  obtain ⟨η,hη,hNative⟩ := exists_actual_native_and_old_cut_contact_marks C₀ E₀ hE₀
  refine ⟨η,hη,?_⟩
  intro Q dlo dhi X ρ R₀ speed count p circle hp hX J hρ hCap hdhi hSmall hLarge hDepth
    E D χ A C aux stop hSeed hAxis hVclear S hS hStat
  have hρ' := (d8OperatorRhoMax_allClearances Q hρ).1
  obtain ⟨N,hN,hNN,hNK,_⟩ := hNative hp hX J hρ' hCap
  have hBank := J.native_bank_radius_lower_of_operator_radius hdhi hSmall hLarge hDepth hρ
  have hFrames := J.disjoint_frame_envelopes hdhi hLarge hρ' hDepth
  have hUpper : Q.upper < Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
  have hCut₀ : Q.C₁*ρ < Q.S := by
    have hPositive : 0 ≤ Q.C₁*ρ := mul_nonneg Q.C₁_nonneg hρ.1.le
    have h := (J.stopLower false).1.trans_lt ((J.stops false).1.2.trans hUpper)
    linarith only [h,hPositive]
  have hCut (tip : Bool) : Q.C₁*(E tip).ρ < Q.S := by
    rw [show (E tip).ρ = ρ from (J.frame tip).radius]
    exact hCut₀
  have hI := (J.native_auxiliary_contacts_of_radius hdhi hLarge hρ' hDepth hCut₀.le hBank).1
  have hTip (tip : Bool) : (E tip).chart.tip.im = if tip then p 1 else -(p 1) := by
    cases tip
    · exact congrArg Complex.im (J.frame false).center
    · exact congrArg Complex.im (J.frame true).center
  obtain ⟨exit,old,hB,hRay,hDisk,hV,hEnd,hStationary,hContact,hAux⟩ :=
    exists_actual_fixed_augmented_physical_event_marks E Q J.N J.R D (fun tip => (J.frame tip).C)
      χ (fun tip => (J.frame tip).orientation) hTip (fun tip => (J.frame tip).Z_eq)
      (fun tip => (J.frame tip).modelRadius) (fun _ => hdhi) (fun _ => hLarge)
      hCut hSeed hFrames hBank hAxis hVclear hNK hI N hN hNN S hS hStat
  exact ⟨exit,old,hB,hRay,hDisk,hV,hEnd,hStationary,hContact,hAux,
    exists_actual_endpoint_enlarged_fixed_event_marks E Q J.N J.R D (p 1) ρ χ stop old hContact⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_native_fixed_and_enlarged_event_calendar
