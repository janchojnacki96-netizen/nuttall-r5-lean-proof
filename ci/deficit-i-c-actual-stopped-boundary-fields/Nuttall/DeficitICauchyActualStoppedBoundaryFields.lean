import Nuttall.DeficitICauchyActualStoppedDeltaBoundary
import Nuttall.DeficitIAiryActualNativeCircleDelta
import Nuttall.DeficitIAiryActualNativeCircleDeltaMeasurable
import Nuttall.DeficitILensEndpointPhysicalSupport

/-! The actual circle budget and measurability, verified native lip
fields, and literal vertical damping all feed one stopped Δ. This is
the quantitative/measure part of D9, not its Cauchy representation. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric MeasureTheory
open TruncatedDeformation CurvedRoot LowerEndpointGraph OuterLog
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open OuterReflection OuterPhysicalPrefactor PhysicalCutClearance
open SzegoLocalTubeBound SzegoPhysicalTube
open LensCommonCollar LensEndpointAngles LensEndpointActualExit
open LensEndpointPhysicalSupport
open PhysicalVerticalOuterBound PhysicalVerticalJumpBound Airy Airy.Saddle
open scoped Matrix.Norms.Operator ComplexConjugate Topology

set_option autoImplicit false

set_option maxHeartbeats 2600000 in
theorem d8ActualStoppedDelta_boundary_fields_of_same_physical_data
    (F : Bool → CauchyLensEndpointAssemblyData)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement N) (circle : Bool → ℝ)
    {C E Xr d ρ δ Kmax Lcap M dlo dhi : ℝ}
    {p : PhaseParameterVector} {χ : ℝ→ℝ} {chart Lc F₁ F₂ : ℂ→ℂ}
    (Q : Scales) (n : ℕ) (hn : 0<n)
    (hE : 0≤E) (hX : RightAnchor C E Xr) (hp : p∈saddleParamDomain C E)
    (hχ : χ=closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr)
    (hd : 0<d) (hda : 128≤d*(p 0))
    (D : PhysicalEndpointInverseCertificate (exteriorPhaseRayPoint (p 0) (p 1) 1 0)
      Lc Q.R Q.S dlo dhi Q.K)
    (DC : Chart Q (exteriorPhaseRayPoint (p 0) (p 1) 1 0) chart F₁ F₂ D.Z D.Z₁ 1)
    (HT : PhysicalCutTubeClearance (p 0) δ Kmax d ρ M 128 (curvedCut (p 1) χ))
    (HS : SzegoLocalTubeData (p 0) (p 1) Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut (p 1) χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard (p 0)))
    (hL : 0≤Lcap) (hρ : 0<ρ) (hρb : ρ≤p 1) (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (hU : Q.U=(10/9:ℝ)*dhi) (hρ₁ : 2*ρ≤1) (hε : 0<p 6)
    (hM : 1<M) (hdhi : 0<dhi) (hC₁ : 2*dhi≤Q.C₁) (hCutρ : Q.C₁*ρ≤Q.S)
    (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hCut : (curvedCut (p 1) χ ∩ {w : ℂ | ‖w-cartPoint (p 0) (p 1)‖=ρ}).Finite)
    (hTip : ∀ tip, (F tip).chart.tip=d8CircleCenter (p 0) (p 1) tip)
    (hOut : ∀ tip, (F tip).o=d8CircleRadial tip)
    (hRad : ∀ tip, (F tip).ρ=ρ) (cM : ℝ) :
    let a := p 0
    let b := p 1
    let ε := p 6
    let q := (n:ℝ)
    let G := physicalSzegoValueCap δ Kmax
    let K := 2*Real.exp (szegoInfinityExponentCap G Lcap)*
      Real.exp (physicalSzegoExponentCap δ Kmax Lcap)*Real.sqrt (Real.sqrt (3*endpointRMax C))
    let κ := exteriorRayDecayCoeff (endpointUMin C) (2*endpointRMax C)
      (endpointBMin C E) (endpointRMax C)/(Q.U*Q.V)^(3/2:ℝ)
    let φ := fun z : ℂ => phaseWithRoot a (p 2) (p 3) (p 4) (p 5) ε z (curvedRoot a b χ z)
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents F N R)
    let Δ := d8ActualStoppedDelta F N R circle chart n a b (p 2) (p 3) (p 4) (p 5) d ε ρ χ
    let ΔL := d8ActualMellinLipDelta n a b (p 2) (p 3) (p 4) (p 5) d ε χ
    let aL := min (endpointSupportDecayConstant Q.V Q.c₁ Q.C₁) cM
    let aV := (exteriorRayDecayCoeff (endpointUMin C) (2*endpointRMax C)
      (endpointBMin C E) (endpointRMax C)/4)*ε
    let Ac := 2*d7CircleConstant Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G)
    let BL := physicalLensJumpPrefactor δ Kmax Lcap 1
    let BV := verticalOuterUniformConstant (szegoInfinityExponentCap G Lcap)
      (endpointRMax C) (endpointRMax C) (endpointRMax C)
    let Bnd := (BL/Real.sqrt ρ)*Real.exp (-(q*aL*ρ^(3/2:ℝ)))
    D7CircleBudget q ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ (D.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ r∈Icc (0:ℝ) Q.S, D.Z (-(r:ℂ))∈curvedCut b χ) →
    (∀ tip : Bool, ∀ t∈Ioi ρ,
      let σ := physicalMellinBankSign tip
      ‖physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d))
          a b (p 2) (p 3) (p 4) (p 5) ε σ d q t‖≤
        (BV/Real.sqrt ρ)*Real.exp (-(q*aV*ρ^(3/2:ℝ)))) →
    ((∀ tip j : Bool, let S := (F tip).analyticSource (.inr (some j))
      AEStronglyMeasurable (fun s => ΔL (S.point s)) (volume.restrict S.support) ∧
      (∀ᵐ s ∂volume.restrict S.support, ‖ΔL (S.point s)‖ ≤ Bnd)) ∧
    (∀ (bank : Bool) (j : D8StoppedLipParent)
        (k : Fin (d8StoppedArcParents F N R (.inr (bank,j))).count),
      let S := A ⟨.inr (bank,j),k⟩
      AEStronglyMeasurable (fun s => ΔL (S.point s)) (volume.restrict S.support) ∧
      (∀ᵐ s ∂volume.restrict S.support, ‖ΔL (S.point s)‖ ≤ Bnd))) →
    (∀ i : D8StoppedArcIndex F N R, ∀ᵐ s ∂volume.restrict (A i).support,
      d9FourJumpBounds q ρ aL aV Ac Ac BL BV ‖Δ i s‖) ∧
    (∀ i : D8StoppedArcIndex F N R,
      AEStronglyMeasurable (Δ i) (volume.restrict (A i).support)) := by
  intro a b ε q G K κ φ A Δ ΔL aL aV Ac BL BV Bnd B7 hBranch hAxis hVert hLips
  have hTip' (tip : Bool) : (F tip).chart.tip=d8CircleCenter a b (!(!tip)) := by
    simpa only [Bool.not_not] using hTip tip
  have hOut' (tip : Bool) : (F tip).o=d8CircleRadial (!(!tip)) := by
    simpa only [Bool.not_not] using hOut tip
  have hCircleMeas (tip : Bool) (j : Fin 24) :
      AEStronglyMeasurable (fun s : ℝ =>
        actualD7CircleDelta q ρ a b d χ chart φ (!tip) (decide (circle tip=1))
          (((F tip).analyticSource (.inl j)).point s))
        (volume.restrict ((F tip).analyticSource (.inl j)).support) :=
    actual_d7_native_circle_delta_aestronglyMeasurable Q n hn hE hX hp hχ hd hda D DC HT HS
      hL hρ hρb hρR hρS hU hρ₁ hε hM hdhi hC₁ hCutρ hSmall hCut
      (!tip) (decide (circle tip=1)) (F tip) (hTip' tip) (hOut' tip) (hRad tip) B7 hBranch hAxis j
  have hCircleNorm (tip : Bool) (j : Fin 24) :
      ∀ᵐ s ∂volume.restrict ((F tip).support (.inl j)),
      ‖actualD7CircleDelta q ρ a b d χ chart φ (!tip) (decide (circle tip=1))
        ((F tip).point (.inl j) s)‖ ≤ Ac/(q*ρ^2) := by
    have H := actual_d7_native_circle_delta_bound Q n hn hE hX hp hχ hd hda D DC HT HS
      hL hρ hρb hρR hρS hU hρ₁ hε hM hdhi hC₁ hCutρ hSmall hCut
      (!tip) (F tip) (circle tip) (hTip' tip) (hOut' tip) (hRad tip) B7 hBranch hAxis j
    simpa only [Ac,mul_div_assoc] using H
  exact d8ActualStoppedDelta_boundary_meas_and_cases F N R circle chart n
    a b (p 2) (p 3) (p 4) (p 5) d ε ρ χ aL aV Ac BL BV
    HS (saddleParamDomain_inputs hE hp).1.u_pos hρ hd hda
    hCircleMeas (fun tip j => (hLips.1 tip j).1) (fun bank j k => (hLips.2 bank j k).1)
    hCircleNorm hVert (fun tip j => (hLips.1 tip j).2) (fun bank j k => (hLips.2 bank j k).2)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedDelta_boundary_fields_of_same_physical_data
