import Nuttall.DeficitILensEndpointActualLift
import Nuttall.DeficitILensEndpointInwardAxis
import Nuttall.DeficitILensHorizontalOverlap

/-! Expose actual axis-to-χ agreement before any lens width ρ is
selected. The real graph and the complex inverse use the same
nested inverse coordinates supplied by the endpoint producer. -/

noncomputable section

namespace Nuttall.DeficitI.LensEndpointInwardAxis

open Complex Set Metric
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointActualLift

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
theorem actual_nested_inward_axis_graph
    {C E X σ r s dlo dhi K T mx my Acc depth rLift : ℝ} {p : PhaseParameterVector}
    (hE : 0 ≤ E) (hX : RightAnchor C E X) (hp : p∈saddleParamDomain C E)
    (hrLift : 0 < rLift)
    (hDepth : ((8/9:ℝ)*dlo)⁻¹*s ≤ depth) (hDepthB : depth ≤ p 1)
    (hDepthG : depth ≤ my*(T/2))
    (hDepthLift : depth ≤ rLift^2/(2*(1+((8/9:ℝ)*dlo)⁻¹/my)))
    (D : PhysicalEndpointInverseCertificate (supportTip p σ) (supportChart p σ) r s dlo dhi K)
    (Ray : PhysicalInwardRayData
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      (supportTip p σ) σ T mx my ((8/9:ℝ)*dlo)⁻¹ Acc)
    (G : PhysicalInwardGraphCertificate
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      (supportTip p σ) σ T mx my ((8/9:ℝ)*dlo)⁻¹ Acc)
    (hChart : ∀ y∈Icc 0 (my*(T/2)),
      supportChart p σ (D.Z (-(G.index y:ℂ))-supportTip p σ)= -(G.index y:ℂ))
    (hLocal : ∀ v∈ball (0:ℂ) rLift, AnalyticAt ℂ (supportPhase p σ) v ∧
      coverL (supportH p σ) (supportKappa σ) v^3= -(3/4:ℂ)*supportPhase p σ v) :
    ∀ t∈Icc 0 s,
      graphPoint (supportCut p X) (D.Z (-(t:ℂ))).im = D.Z (-(t:ℂ)) := by
  have hParams := saddleParamDomain_inputs hE hp
  have haX : p 0<X := by linarith only [hParams.2.1,hX.1,endpointRMax_pos C]
  have hχ (y : ℝ) (hy : y∈Icc 0 depth) : G.X y=supportCut p X (σ*p 1-σ*y) :=
    inwardGraph_eq_closedZeroCoordinate hParams.1 Ray.sign Ray.y_pos Ray.speed_pos hrLift haX
      (hX.2 p hp) hDepthB hDepthG hDepthLift Ray.anchor G
      (fun v hv => (hLocal v hv).2) hChart y hy
  have hmem : ∀ t∈Icc 0 s, D.Z (-(t:ℂ))∈curvedCut (p 1) (supportCut p X) :=
    actual_inward_axis_mem_curvedCut D Ray G hDepth hDepthB hDepthG hχ
  intro t ht
  let z := D.Z (-(t:ℂ))
  have hz : z.re = supportCut p X z.im :=
    (show z.im∈Icc (-(p 1)) (p 1) ∧ z.re=supportCut p X z.im from hmem t ht).2
  change graphPoint (supportCut p X) z.im = z
  apply Complex.ext
  · simpa [graphPoint,Complex.mul_re] using hz.symm
  · simp [graphPoint,Complex.mul_im]

end Nuttall.DeficitI.LensEndpointInwardAxis

#print axioms Nuttall.DeficitI.LensEndpointInwardAxis.actual_nested_inward_axis_graph
