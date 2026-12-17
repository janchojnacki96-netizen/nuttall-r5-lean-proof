import Nuttall.DeficitIIFirstModeSquareCircleLocalProbeReceipt
import Nuttall.DeficitICauchyActualRadialNativeCellProjections
import Nuttall.DeficitINativeTurnPhysicalChartData
import Nuttall.DeficitIActualEndpointProfileMarksAndNativeImage
import Nuttall.DeficitIOpenedLipGraphNormalSides

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
noncomputable section
set_option autoImplicit false

/-- At the exact supported refined parallel point, the child samples agree with
the literal parent samples, including the orientation on both tips. -/
theorem firstMode_native_parallel_child_probes_eq_parent
    (G : D10ActualStoppedContour) (tip right : Bool)
    {Lc : ℂ → ℂ} {dlo dhi ρ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (hLiteral : (G.R right (.inl (tip,true))).StoppedRadialLiteral
      D (endpointLensUpper tip right) true ρ G.Q.c₁ G.Q.C₁ stop)
    (circle : Bool → ℝ)
    (i : Fin (G.R right (.inl (tip,true))).cells.count) (s : ℝ) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,true)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let bank := endpointLensUpper tip right
    let d := G.Q.C₁*ρ
    let v := d8PhysicalLensTurnD D.Z₁ ρ G.Q.c₁ G.Q.C₁ bank
    let W := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ G.Q.c₁ G.Q.C₁ bank r))
      v (2*d) (d/2) G.Q.S
    let V := cauchyCurveArclengthTangent v (2*d) (d/2) G.Q.S
    let L := cauchyCurveArclength v (2*d) stop
    let x := s + (G.R right (.inl (tip,true))).start i
    let o : ℝ := if tip then -1 else 1
    s ∈ A.support →
    A.point s = W x ∧ A.tangent s = V x ∧
    ∀ τ t : ℝ,
      d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction) τ t j s =
        openedLipPhysicalNormal (W x) (V x) (o*τ) t := by
  intro j A bank d v W V L x o hs
  have hc := hLiteral.nativeCell i
  change CauchyNativeParentArcCell A W V L
    ((G.R right (.inl (tip,true))).start i)
    (d8LensSubdivisionCurvature dlo dhi G.Q.K ρ G.Q.C₁)
    ((G.R right (.inl (tip,true))).length) at hc
  have hp : A.point s = W x := by simpa [x,add_comm] using hc.point hs
  have ht : A.tangent s = V x := by simpa [x,add_comm] using hc.tangent hs
  have ho : d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) j.1 = o := rfl
  refine ⟨hp,ht,?_⟩
  intro τ t
  change openedLipPhysicalNormal (A.point s) (A.tangent s)
    (d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction) j.1 * τ) t = _
  rw [hp,ht,ho]

end
end Nuttall.DeficitII
