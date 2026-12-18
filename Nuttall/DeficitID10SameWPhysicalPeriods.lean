import Nuttall.DeficitID10ActualFixedBadBoundaryReceipts
import Nuttall.DeficitID10NativeLiteralCauchyIntegrability

/-! The actual boundary constructor chooses one native D10 record
after the coefficient row and its moments are known. The remaining
B period is for that very record. Its weighted integrability is not
a separate analytic assumption, and the artificial exception set is
not part of the original integration support. -/

noncomputable section

namespace Nuttall.DeficitI.D10ActualStoppedContour

open Complex Set MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open scoped BigOperators Topology

set_option autoImplicit false

set_option maxHeartbeats 800000 in
theorem fixedBad_coefficients_of_same_W_physical_periods
    (G : D10ActualStoppedContour) (J : Set ℂ) (Y : Finset ℝ)
    (q p : ℕ) (t a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (ell : ℂ)
    (W : ∀ (c : Fin p → ℂ), c ≠ 0 → D10LiteralMomentZero q p a b d ε χ c →
      Σ β : ℝ, D10NativeBoundaryData G.E G.N G.R (q:ℝ) ρ β G.Sasm
        (G.H q p a b u h R₀ lam d ε ρ χ ell c)) :
    let A := d10StoppedSource G.E G.N G.R
    let H := G.H q p a b u h R₀ lam d ε ρ χ ell
    (∀ (c : Fin p → ℂ), c ≠ 0 → D10LiteralMomentZero q p a b d ε χ c →
      Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (scaledMellinWeight q t d))) →
    (∀ (c : Fin p → ℂ) (hc : c ≠ 0) (hMom : D10LiteralMomentZero q p a b d ε χ c),
      let V := (W c hc hMom).2
      ∀ (k : Fin 2) (z : ℂ), z∉G.Sasm → z∉J → z.im∉Y →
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
  intro A H hInt hPeriod c hc hMom
  have hPar : (⋃ i, (A i).closedSource) =
      ⋃ j, (d8StoppedContourSource G.E G.N j).closedSource :=
    CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents G.E G.N G.R)
  have hCarrier : G.Sasm=⋃ i, (A i).closedSource :=
    G.hSasm.trans ((d8StoppedContour_closedSources_eq G.E G.N G.Lip G.hLip).symm.trans hPar.symm)
  let V := W c hc hMom
  refine ⟨V.1,V.2,hInt c hc hMom,?_⟩
  intro k z hzS hzJ hzY
  have h := hPeriod c hc hMom k z hzS hzJ hzY
    (fun i => V.2.literalWeighted_integrableOn hCarrier hzS i k)
  simpa only [V,D10NativeBoundaryData.literalIntegral,WithLp.ofLp_toLp] using h

end Nuttall.DeficitI.D10ActualStoppedContour

#print axioms Nuttall.DeficitI.D10ActualStoppedContour.fixedBad_coefficients_of_same_W_physical_periods
