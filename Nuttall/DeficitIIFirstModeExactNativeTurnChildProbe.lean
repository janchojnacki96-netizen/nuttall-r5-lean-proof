import Nuttall.DeficitIIFirstModeSquareCircleLocalProbeReceipt
import Nuttall.DeficitICauchyActualRadialNativeCellProjections
import Nuttall.DeficitINativeTurnPhysicalChartData
import Nuttall.DeficitIActualEndpointProfileMarksAndNativeImage
import Nuttall.DeficitIOpenedLipGraphNormalSides

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
noncomputable section
set_option autoImplicit false

/-- At the exact supported refined turn point, the child samples agree with
the literal parent samples, including the orientation on both tips. -/
theorem firstMode_native_turn_child_probes_eq_parent
    (G : D10ActualStoppedContour) (tip right : Bool)
    {Lc : ℂ → ℂ} {dlo dhi ρ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (hLiteral : (G.R right (.inl (tip,false))).StoppedRadialLiteral
      D (endpointLensUpper tip right) false ρ G.Q.c₁ G.Q.C₁ stop)
    (circle : Bool → ℝ)
    (i : Fin (G.R right (.inl (tip,false))).cells.count) (s : ℝ) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,false)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let T := D.nativeTurnFrame ρ G.Q.c₁ G.Q.C₁ tip right
    let x := s + (G.R right (.inl (tip,false))).start i
    let o : ℝ := if tip then -1 else 1
    s ∈ A.support →
    A.point s = T.point x ∧ A.tangent s = T.tangent x ∧
    ∀ τ t : ℝ,
      d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction) τ t j s =
        openedLipPhysicalNormal (T.point x) (T.tangent x) (o*τ) t := by
  intro j A T x o hs
  have hc := hLiteral.nativeCell i
  change CauchyNativeParentArcCell A T.point T.tangent T.len
    ((G.R right (.inl (tip,false))).start i)
    (d8LensSubdivisionCurvature dlo dhi G.Q.K ρ G.Q.C₁)
    ((G.R right (.inl (tip,false))).length) at hc
  have hp : A.point s = T.point x := by simpa [x,add_comm] using hc.point hs
  have ht : A.tangent s = T.tangent x := by simpa [x,add_comm] using hc.tangent hs
  have ho : d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) j.1 = o := rfl
  refine ⟨hp,ht,?_⟩
  intro τ t
  change openedLipPhysicalNormal (A.point s) (A.tangent s)
    (d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction) j.1 * τ) t = _
  rw [hp,ht,ho]

end
end Nuttall.DeficitII
