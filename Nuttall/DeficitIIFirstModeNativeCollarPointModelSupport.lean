import Nuttall.DeficitICauchyActualClosedCollarModelSupport
import Nuttall.DeficitIIFirstModeExactNativeCollarChildProbe
import Nuttall.DeficitILensEndpointActualExit

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensEndpointAngles
open LensHorizontalOverlap LensPhysicalOrientation LensActualEndpointSupport
noncomputable section
set_option autoImplicit false

/-- Each physical supported collar point is in the actual endpoint model
image, including its endpoint points. This is a pointwise statement. -/
theorem firstMode_actual_native_collar_point_mem_model_support
    (G : D10ActualStoppedContour) (tip right : Bool) {Lc : ℂ → ℂ}
    {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (hZ : (G.E tip).chart.Z = D.Z)
    (i : Fin (d8StoppedArcParents G.E G.N G.R
      (.inl (tip,.inr (some (endpointLensUpper tip right))))).count) (s : ℝ) :
    let k := endpointLensUpper tip right
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inl (tip,.inr (some k)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let P := (G.E tip).collar k
    P.stop = G.Q.C₁*(G.E tip).ρ →
    s ∈ A.support →
    A.point s ∈ D.Z '' modelSupport (G.E tip).ρ G.Q.c₁ G.Q.C₁ P.start G.Q.upper k := by
  intro k j A P hStop hs
  let slot : CauchyLensEndpointPiece := .inr (some k)
  change s ∈ ((G.E tip).analyticSource slot).support at hs
  have hc : A.point s ∈ ((G.E tip).analyticSource slot).closedSource :=
    subset_closure ⟨s,hs,rfl⟩
  change A.point s ∈ ((G.E tip).analyticSource (.inr (some k))).closedSource at hc
  rw [(G.E tip).collar_closedSource k] at hc
  obtain ⟨t,ht,he⟩ := hc
  change t ∈ Icc P.start P.stop at ht
  have hRay : (G.E tip).chart.point k t = D.Z (lensRay k t) := by
    rw [CauchyLensEndpointChart.point,hZ,LensEndpointActualExit.airyDirection_mul_eq_lensRay]
  refine ⟨lensRay k t,Or.inl (Or.inl ⟨t,⟨ht.1,ht.2.trans_eq hStop⟩,rfl⟩),?_⟩
  exact hRay.symm.trans he

end
end Nuttall.DeficitII
