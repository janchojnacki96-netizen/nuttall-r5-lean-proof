import Nuttall.DeficitID10SameWPhysicalPeriods
import Nuttall.DeficitID10ActualAugmentedCarrierSubset

/-! The exact B finite-atlas period is stated off its augmented
carrier. Use the same W and the same weighted native sum to feed
the expanded D10 fixed-Bad coefficient input. -/

noncomputable section

namespace Nuttall.DeficitI.D10ActualStoppedContour

open Complex Set MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open scoped BigOperators Topology

set_option autoImplicit false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem expandedFixedBad_coefficients_of_same_W_augmented_periods
    (G : D10ActualStoppedContour) (Y : Finset ℝ)
    {Lchart : Bool → ℂ → ℂ} {dlo dhi : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip
      (Lchart tip) G.Q.R G.Q.S dlo dhi G.Q.K)
    (q p : ℕ) (t a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (ell : ℂ)
    (W : ∀ (c : Fin p → ℂ), c ≠ 0 → D10LiteralMomentZero q p a b d ε χ c →
      Σ β : ℝ, D10NativeBoundaryData G.E G.N G.R (q:ℝ) ρ β G.Sasm
        (G.H q p a b u h R₀ lam d ε ρ χ ell c)) :
    let A := d10StoppedSource G.E G.N G.R
    let H := G.H q p a b u h R₀ lam d ε ρ χ ell
    let J := d8ActualCompactInternalInterfaces G.E D G.Q.C₁ b χ ∪ d8ActualShortOriginalVerticals G.E
    let carrier := ⋃ i, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ i
    (∀ (c : Fin p → ℂ), c ≠ 0 → D10LiteralMomentZero q p a b d ε χ c →
      Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (scaledMellinWeight q t d))) →
    (∀ (c : Fin p → ℂ) (hc : c ≠ 0) (hMom : D10LiteralMomentZero q p a b d ε χ c),
      let V := (W c hc hMom).2
      ∀ (k : Fin 2) (z : ℂ), z∉carrier → z.im∉Y →
      let L (i : D8StoppedArcIndex G.E G.N G.R) (s : ℝ) : ℂ :=
        (cauchyArcCauchyScale (d10StoppedOrientation V.circle V.kind i : ℂ) *
          ((A i).tangent s/((A i).point s-z))) *
          (d8RowMul (V.Hminus i s) (V.Δ i s)).ofLp k
      (∀ i, IntegrableOn (L i) (A i).support volume) →
      (H c z).ofLp k = ∑ i, ∫ s in (A i).support, L i s) →
    ∀ (c : Fin p → ℂ), c ≠ 0 → D10LiteralMomentZero q p a b d ε χ c →
      ∃ β : ℝ, ∃ V : D10NativeBoundaryData G.E G.N G.R (q:ℝ) ρ β G.Sasm (H c),
        Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
          (scaledMellinWeight q t d)) ∧
        ∀ (k : Fin 2) z, z∉G.Sasm → z∉J → z.im∉Y →
          (H c z).ofLp k=(V.literalIntegral z).ofLp k := by
  intro A H J carrier hInt hPeriod
  have hPar : (⋃ i, (A i).closedSource) =
      ⋃ j, (d8StoppedContourSource G.E G.N j).closedSource :=
    CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents G.E G.N G.R)
  have hCarrier : G.Sasm=⋃ i, (A i).closedSource :=
    G.hSasm.trans ((d8StoppedContour_closedSources_eq G.E G.N G.Lip G.hLip).symm.trans hPar.symm)
  have hFit : carrier ⊆ G.Sasm ∪ J :=
    d8AugmentedHeightCarrier_subset_native_and_oldVerticalExceptions G.E G.N G.R D χ G.Sasm hCarrier
  refine G.fixedBad_coefficients_of_same_W_physical_periods J Y q p t a b u h R₀ lam d ε ρ χ ell
    W hInt ?_
  intro c hc hMom V k z hzS hzJ hzY L hL
  have hzC : z∉carrier := fun hz => (hFit hz).elim hzS hzJ
  exact hPeriod c hc hMom k z hzC hzY hL

end Nuttall.DeficitI.D10ActualStoppedContour

#print axioms Nuttall.DeficitI.D10ActualStoppedContour.expandedFixedBad_coefficients_of_same_W_augmented_periods
