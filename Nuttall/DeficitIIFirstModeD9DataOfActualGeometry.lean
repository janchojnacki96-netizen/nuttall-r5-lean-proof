import Nuttall.DeficitIIFirstModeAugmentedD9DataOfBankPairs
import Nuttall.DeficitIIFirstModeAugmentedPhysicalProbes
import Nuttall.DeficitID10ActualNativeGeometryContour

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open RightStripBoundary LensEndpointActualLift LensHorizontalOverlap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 6300000 in
/-- The actual refined geometry already carries the off-diagonal matrix,
uniform Cauchy bound and anchor information. Use that matrix in D9,
with the same physical jumps and coefficient vector. -/
theorem firstMode_d9_data_of_actual_geometry_and_banks
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (hχ : ContinuousOn (supportCut p X) (Icc (-(p 1)) (p 1)))
    (hFrames : Disjoint (J.contour.E true).closedEnvelope (J.contour.E false).closedEnvelope)
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ Q.C₁)
    (hCut : ∀ tip, Q.C₁*(J.contour.E tip).ρ ≤ Q.S)
    (hRadius : ∀ bank tip z, z∈d8StoppedNativeBankCarrier J.contour.E J.contour.N bank →
      (J.contour.E tip).ρ≤‖z-(J.contour.E tip).chart.tip‖)
    {q aL aV Ap Am BL BV : ℝ}
    (budget : D9ScalarBudget q ρ aL aV Ap Am BL BV
      ((d10NativeCountConstant Q R₀ dlo dhi count)^2 *
        d8ActualEntryCap Q dlo dhi (d10NativeMiddleSpeed Q R₀ speed)))
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (marks : Finset ℝ) (H : ℂ → D8Row)
    (Hp Hm : FirstModeArc J.contour → ℝ → D8Row)
    (Δ : FirstModeArc J.contour → ℝ → D8JumpMatrix) :
    let G := J.contour
    let D := fun tip => (J.frame tip).D
    let χ := supportCut p X
    let F := ⋃ i, d8AugmentedHeightParentCarrier G.E G.N G.R D Q.C₁ (p 1) χ i
    let A := firstModeNativeSource G
    let μ := fun i => (volume : Measure ℝ).restrict (A i).support
    let kind := fun (_:Bool) => d8StoppedLipParent_direction
    (∀ i, ∀ᵐ s ∂(μ i), (A i).point s ∉ curvedCut (p 1) χ) →
    (∀ i, ((A i).support ∩ (fun s => ((A i).point s).im) ⁻¹' (marks : Set ℝ)).Finite) →
    (∀ i, ∀ᵐ s ∂(μ i), d9FourJumpBounds q ρ aL aV Ap Am BL BV ‖Δ i s‖) →
    (∀ i, FirstModeNativeSequenceBankPair G circle kind κ H i (Δ i) (Hp i) (Hm i)) →
    (∀ i, AEStronglyMeasurable (Δ i) (μ i)) →
    ∃ B₉ : FirstModeAugmentedD9Data G q ρ (F ∪ Complex.im ⁻¹' (marks : Set ℝ)) H,
      B₉.circle = circle ∧ B₉.kind = kind ∧ B₉.Hminus = Hm ∧ B₉.Δ = Δ := by
  intro G D χ F A μ kind hOld hFinite hCases hBanks hMeas
  obtain ⟨T,hMatrix⟩ := J.matrix
  have hMiss : ∀ i, ∀ᵐ s ∂(μ i), ∀ τ : ℝ, τ=1 ∨ τ= -1 →
      ∀ᶠ h in 𝓝[>] (0:ℝ), d10StoppedProbe circle kind τ h i s ∉ G.Sasm := by
    intro i
    exact (J.normal i).mono (fun _ hs => hs.2)
  have hAug := firstMode_actual_augmented_normal_probes_of_ae_cut_clearance G D hχ hFrames
    (fun _ => hdhi) (fun _ => hC) hCut hRadius hOld circle kind hMiss
  let B₉ := firstMode_augmented_d9_data_of_native_bank_pairs G circle kind hCircle T
    hMatrix budget κ hκ F marks H Hp Hm Δ hCases J.anchors hFinite hAug hBanks hMeas
  exact ⟨B₉,rfl,rfl,rfl,rfl⟩

end
end Nuttall.DeficitII
