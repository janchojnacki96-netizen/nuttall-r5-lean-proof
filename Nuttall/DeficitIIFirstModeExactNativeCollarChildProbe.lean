import Nuttall.DeficitIIFirstModeSquareCircleLocalProbeReceipt

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensEndpointAngles
open LensHorizontalOverlap LensPhysicalOrientation
noncomputable section
set_option autoImplicit false

/-- The selected native collar source uses exactly the unshifted
collar arclength point and velocity, with the original physical sign. -/
theorem firstMode_actual_native_collar_probes_eq_parent
    (G : D10ActualStoppedContour) (tip right : Bool) (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (i : Fin (d8StoppedArcParents G.E G.N G.R
      (.inl (tip,.inr (some (endpointLensUpper tip right))))).count)
    (s : ℝ) :
    let k := endpointLensUpper tip right
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inl (tip,.inr (some k)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let P := (G.E tip).collar k
    let o : ℝ := if tip then -1 else 1
    s ∈ A.support →
    s ∈ Icc 0 P.len ∧ A.point s = P.point s ∧ A.tangent s = P.velocity s ∧
    ∀ τ t : ℝ, d10StoppedProbe circle kind τ t j s =
      openedLipPhysicalNormal (P.point s) (P.velocity s) (o*τ) t := by
  intro k j A P o hs
  let slot : CauchyLensEndpointPiece := .inr (some k)
  change s ∈ ((G.E tip).analyticSource slot).support at hs
  have hClosed : s ∈ (G.E tip).support slot := (G.E tip).analyticSource_support slot ▸ hs
  have hp : A.point s = P.point s := (G.E tip).analyticSource_point slot hClosed
  have ht : A.tangent s = P.velocity s := (G.E tip).analyticSource_tangent slot hClosed
  have ho : d8StoppedContourOrientation circle kind j.1 = o := rfl
  refine ⟨hClosed,hp,ht,?_⟩
  intro τ t
  change openedLipPhysicalNormal (A.point s) (A.tangent s)
    (d8StoppedContourOrientation circle kind j.1 * τ) t = _
  rw [hp,ht,ho]

end
end Nuttall.DeficitII
