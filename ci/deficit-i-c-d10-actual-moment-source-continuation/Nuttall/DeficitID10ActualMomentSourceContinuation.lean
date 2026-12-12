import Nuttall.DeficitID10ActualStoppedPointNonzero
import Nuttall.DeficitIMellinActualLensRowIdentity

/-! For one candidate coefficient with literal homogeneous moments,
obtain the exact raw-source integrability and D7 global far field
required by D10. No new contour, weight, or coefficient is chosen. -/

namespace Nuttall.DeficitI

open Complex Set MeasureTheory TruncatedDeformation CurvedRoot HomogeneousRow
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1200000 in
theorem actual_mellin_raw_density_and_far_field_of_literal_moments
    {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (t : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    {a b Xr δ L M : ℝ} {χ : ℝ → ℝ} (c : Fin p → ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128 ≤ d*a →
    D10LiteralMomentZero q p a b d ε χ c →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) ∧
    (∃ RF KF : ℝ, 0 < RF ∧ 0 ≤ KF ∧ ∀ w : ℂ, RF ≤ ‖w‖ →
      w ∉ range (physicalMomentPoint a b χ) →
      ‖physicalMellinY₂ q p a b d ε χ c w‖ ≤ KF/‖w‖^(p+1)) := by
  intro ε d ρ Kmax U HT HS hClear hMom
  have hM := hMom
  unfold D10LiteralMomentZero at hM
  have hI : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)) := by
    simpa only [pow_zero,one_mul] using (hM 0 hp).1
  have hRight (y : ℝ) (hy : y ∈ Ioo (-b) b) : a ≤ χ y :=
    (HS.graph.graph_value y hy).1.le
  have hRaw := actualMellin_rawDensity_eq_physicalDensity hq t hX c hRight hClear
  refine ⟨?_,?_⟩
  · rw [hRaw]
    exact hI
  · simpa only [physicalMellinY₂] using actual_mellin_source_D7_farField hq t hX c HT HS hM

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_raw_density_and_far_field_of_literal_moments
