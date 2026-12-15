import Nuttall.DeficitIIFirstModeAugmentedHorizontalFibres
import Nuttall.DeficitID10ActualNativeHeightFibreGeometry

namespace Nuttall.DeficitI
open Complex Set LensCommonCollar RightStripBoundary LensEndpointActualLift LensHorizontalOverlap
open LensPhysicalOrientation EndpointPositivity AnalyticEndpointChart TruncatedDeformation
noncomputable section

/-- The excluded abscissae are finite for the exact parent contour
used by the stopped row. The passage from refined to parent carriers
preserves the closed sets, and the original source and both Airy
interface families remain separate. -/
theorem D10ActualNativeGeometry.parent_source_and_interfaces_finite_horizontal_fibre
    {Q : Scales} {dlo dhi X ρ R₀ speed count C E₀ : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hE₀ : 0 ≤ E₀) (hp : p ∈ saddleParamDomain C E₀) (hε : 0 < p 6)
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hCut : Q.C₁*ρ < Q.S)
    (hSeed : ∀ (tip k : Bool), ∃ t : ℝ, t ∈ Ioo (-(J.frame tip).E.chart.R) (J.frame tip).E.chart.R ∧
      ((J.frame tip).E.chart.velocity k t).im ≠ 0)
    (y : ℝ) :
    let E := J.contour.E
    ({x : ℝ | cartPoint x y ∈ ((⋃ j, (d8StoppedContourSource E J.N j).closedSource) ∪
      range (physicalMomentPoint (p 0) (p 1) (supportCut p X))) ∪
      (d8InternalAirySectorInterfaces (J.frame false).D Q.C₁ ρ ∪
        d8InternalAirySectorInterfaces (J.frame true).D Q.C₁ ρ)}).Finite := by
  intro E
  have hh (tip : Bool) : Q.C₁*(E tip).ρ < Q.S := by
    change Q.C₁*(J.frame tip).E.ρ < Q.S
    rwa [(J.frame tip).radius]
  have h := actual_stopped_native_source_and_interfaces_finite_horizontal_fibre E Q J.N J.R
    (fun tip => (J.frame tip).D) (fun tip => (J.frame tip).C)
    (fun tip => (J.frame tip).Z_eq) (fun tip => (J.frame tip).modelRadius)
    hSmall hh hSeed (fun tip => (J.frame tip).orientation)
    (p 0) (p 1) y (supportCut p X)
    (J.native_height_fibres_finite hE₀ hp hε hρ hSmall hdlo hdhi (finite_singleton y))
  rw [CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents E J.N J.R)] at h
  change ({x : ℝ | cartPoint x y ∈ ((⋃ j, (d8StoppedContourSource E J.N j).closedSource) ∪
    range (physicalMomentPoint (p 0) (p 1) (supportCut p X))) ∪
    (d8InternalAirySectorInterfaces (J.frame false).D Q.C₁ (J.frame false).E.ρ ∪
      d8InternalAirySectorInterfaces (J.frame true).D Q.C₁ (J.frame true).E.ρ)}).Finite at h
  simpa only [(J.frame false).radius,(J.frame true).radius] using h

end
end Nuttall.DeficitI
