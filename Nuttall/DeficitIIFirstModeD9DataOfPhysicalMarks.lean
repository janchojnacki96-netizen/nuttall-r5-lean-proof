import Nuttall.DeficitIIFirstModeD9DataOfActualGeometry
import Nuttall.DeficitIIFirstModeActualNativeAvoidMarkedCutAE
import Nuttall.DeficitID10ActualNativeBankRadiusLower

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open RightStripBoundary LensEndpointActualLift LensHorizontalOverlap EndpointPositivity
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 6300000 in
/-- Discharge the separate envelope, bank-distance and finite-height
inputs of D9 from one physical frame and its marked contacts. -/
theorem firstMode_d9_data_of_physical_marks
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (S : TempoA16Saddle e lam)
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (hχ : ContinuousOn (supportCut p X) (Icc (-(p 1)) (p 1)))
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (hTip : (J.contour.E true).chart.tip = endpointPoint S.a S.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hU : (J.frame true).D.Z = U.Z) (hL : (J.frame false).D.Z = L.Z)
    (hρ : ρ ∈ Ioc 0 (d8OperatorRhoMax Q)) (hρMax : ρ ∈ Ioc 0 Q.ρmax)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdlo : 0 < dlo)
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ Q.C₁) (hDepth : Q.V*Q.S ≤ p 1)
    (hClip : Q.C₁*ρ ≤ Q.S)
    {q aL aV Ap Am BL BV : ℝ}
    (budget : D9ScalarBudget q ρ aL aV Ap Am BL BV
      ((d10NativeCountConstant Q R₀ dlo dhi count)^2 *
        d8ActualEntryCap Q dlo dhi (d10NativeMiddleSpeed Q R₀ speed)))
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (marks : Finset ℝ) (h0 : (0:ℝ) ∈ marks) (H : ℂ → D8Row)
    (Hp Hm : FirstModeArc J.contour → ℝ → D8Row)
    (Δ : FirstModeArc J.contour → ℝ → D8JumpMatrix) :
    let G := J.contour
    let D := fun tip => (J.frame tip).D
    let χ := supportCut p X
    let F := ⋃ i, d8AugmentedHeightParentCarrier G.E G.N G.R D Q.C₁ (p 1) χ i
    let A := firstModeNativeSource G
    let μ := fun i => (volume : Measure ℝ).restrict (A i).support
    let kind := fun (_:Bool) => d8StoppedLipParent_direction
    (∀ i z, z ∈ (A i).closedSource → z ∈ curvedCut (p 1) χ → z.im ∈ marks) →
    (∀ i, ∀ᵐ s ∂(μ i), d9FourJumpBounds q ρ aL aV Ap Am BL BV ‖Δ i s‖) →
    (∀ i, FirstModeNativeSequenceBankPair G circle kind κ H i (Δ i) (Hp i) (Hm i)) →
    (∀ i, AEStronglyMeasurable (Δ i) (μ i)) →
    ∃ B₉ : FirstModeAugmentedD9Data G q ρ (F ∪ Complex.im ⁻¹' (marks : Set ℝ)) H,
      B₉.circle = circle ∧ B₉.kind = kind ∧ B₉.Hminus = Hm ∧ B₉.Δ = Δ := by
  intro G D χ F A μ kind hContacts hCases hBanks hMeas
  have hf := firstMode_actual_native_finite_height_of_signed_saddle S J U L he heSmall hbudget
    hTip hsu hsl hrl hU hL hρ.1 hSmall hdlo hdhi marks.finite_toSet
  have ho := firstMode_actual_native_ae_avoid_old_cut_and_real S J U L he heSmall hbudget
    hTip hsu hsl hrl hU hL hρ.1 hSmall hdlo hdhi marks h0 hContacts
  have hCut (tip : Bool) : Q.C₁*(J.contour.E tip).ρ ≤ Q.S := by
    rw [show (J.contour.E tip).ρ = ρ from (J.frame tip).radius]
    exact hClip
  exact firstMode_d9_data_of_actual_geometry_and_banks J hCircle hχ
    (J.disjoint_frame_envelopes hdhi hC hρMax hDepth) hdhi hC hCut
    (J.native_bank_radius_lower_of_operator_radius hdhi hSmall hC hDepth hρ)
    budget κ hκ marks H Hp Hm Δ (fun i => (ho i).mono fun _ hs => hs.1)
    hf hCases hBanks hMeas

end
end Nuttall.DeficitII
