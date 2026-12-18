import Nuttall.DeficitIIFirstModeAugmentedD9Data
import Nuttall.DeficitIIFirstModeNativeSequenceBankFamilyCases
import Nuttall.DeficitIIFirstModeNativeProbesAvoidMarkedHeights

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4800000 in
/-- Use the very same signed physical bank pair for square assembly
and D9. The added heights only restrict evaluation; no artificial
source or matrix block is introduced. -/
def firstMode_augmented_d9_data_of_native_bank_pairs
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (T : ℝ → ℝ → CauchyPaddedBlocks (FirstModeArc G))
    {q ρ aL aV Ap Am BL BV C B : ℝ}
    (certificate : D8StoppedArcMatrixCertificate
      G.E G.N G.R circle kind ((C^2*B)*(ρ^2)⁻¹) T)
    (budget : D9ScalarBudget q ρ aL aV Ap Am BL BV (C^2*B))
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (F : Set ℂ) (marks : Finset ℝ) (H : ℂ → D8Row)
    (Hp Hm : FirstModeArc G → ℝ → D8Row)
    (Δ : FirstModeArc G → ℝ → D8JumpMatrix) :
    let A := firstModeNativeSource G
    let μ := fun i => (volume : Measure ℝ).restrict (A i).support
    (∀ i, ∀ᵐ s ∂(μ i), d9FourJumpBounds q ρ aL aV Ap Am BL BV ‖Δ i s‖) →
    (∀ i j, i ≠ j → ∀ᵐ s ∂(μ i), (A i).point s ∉ (A j).closedSource) →
    (∀ i, ((A i).support ∩ (fun s => ((A i).point s).im) ⁻¹' (marks : Set ℝ)).Finite) →
    (∀ i, ∀ᵐ s ∂(μ i), ∀ τ : ℝ, τ=1 ∨ τ= -1 →
      ∀ᶠ h in 𝓝[>] (0:ℝ), d10StoppedProbe circle kind τ h i s ∉ F) →
    (∀ i, FirstModeNativeSequenceBankPair G circle kind κ H i (Δ i) (Hp i) (Hm i)) →
    (∀ i, AEStronglyMeasurable (Δ i) (μ i)) →
    FirstModeAugmentedD9Data G q ρ (F ∪ Complex.im ⁻¹' (marks : Set ℝ)) H := by
  intro A μ hCases hAnchor hFinite hAvoid hBank hMeas
  refine {
    circle := circle
    kind := kind
    hCircle := hCircle
    T := T
    aL := aL
    aV := aV
    Ap := Ap
    Am := Am
    BL := BL
    BV := BV
    C := C
    B := B
    certificate := certificate
    budget := budget
    κ := κ
    hκ := hκ
    Hplus := Hp
    Hminus := Hm
    Δ := Δ
    hCases := hCases
    hAnch := hAnchor
    hMiss := firstMode_native_probes_avoid_marked_height_extension G circle kind F marks hFinite hAvoid
    hFin := fun i => (hBank i).2.1
    hMeas := hMeas
    hPlus := ?_
    hMinus := ?_
    hJump := ?_ }
  · intro i k
    have hc : Continuous (fun w : D8Row => w.ofLp k) :=
      (continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℂ))
    exact (hBank i).2.2.mono (fun _ s => hc.continuousAt.tendsto.comp s.2.1)
  · intro i k
    have hc : Continuous (fun w : D8Row => w.ofLp k) :=
      (continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℂ))
    exact (hBank i).2.2.mono (fun _ s => hc.continuousAt.tendsto.comp s.2.2)
  · intro i
    exact (ae_restrict_iff' (A i).support_measurable).mp ((hBank i).2.2.mono fun _ s => s.1)

end
end Nuttall.DeficitII
