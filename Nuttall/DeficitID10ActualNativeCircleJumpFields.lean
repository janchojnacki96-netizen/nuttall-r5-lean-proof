import Nuttall.DeficitIAiryActualNativeCircleDelta
import Nuttall.DeficitIAiryActualNativeCircleDeltaMeasurable

/-! Exact circle fields needed by the stopped W constructor, using its
literal Fin24 frame, orientation and support measures. The cutoff for
finite contact with the old cut is fixed before the physical inputs. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric MeasureTheory TruncatedDeformation CurvedRoot LowerEndpointGraph
open LensCommonCollar RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance PhysicalPhaseAdapter SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open OuterPhysicalPrefactor Airy Airy.Saddle
open scoped Matrix Matrix.Norms.Operator

set_option autoImplicit false

def d8ActualNativeCircleJumpCap (Q : Scales) (C δ Kmax Lcap : ℝ) : ℝ :=
  let G := physicalSzegoValueCap δ Kmax
  let K := 2*Real.exp (szegoInfinityExponentCap G Lcap)*
    Real.exp (physicalSzegoExponentCap δ Kmax Lcap)*Real.sqrt (Real.sqrt (3*endpointRMax C))
  2*d7CircleConstant Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G)

theorem d8ActualNativeCircleJumpCap_nonneg (Q : Scales) (C δ Kmax Lcap : ℝ) :
    0≤d8ActualNativeCircleJumpCap Q C δ Kmax Lcap := by
  have hv := Q.V_pos
  unfold d8ActualNativeCircleJumpCap d7CircleConstant d7AuxConstant
  positivity

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem exists_actual_d7_native_circle_jump_fields (C E : ℝ) (hE : 0≤E) :
    ∃ η : ℝ, 0<η ∧ ∀ {Xr d ρ δ Kmax Lcap M dlo dhi : ℝ}
    {p : PhaseParameterVector} {χ : ℝ→ℝ} {chart Lc F₁ F₂ : ℂ→ℂ}
    (Q : Scales) (n : ℕ) (hn : 0<n)
    (hX : RightAnchor C E Xr) (hp : p∈saddleParamDomain C E)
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

    (hRadius : ρ≤η) (frames : Bool→CauchyLensEndpointAssemblyData) (circle : Bool→ℝ)
    (hFrameTip : ∀ tip, (frames tip).chart.tip=d8CircleCenter (p 0) (p 1) tip)
    (hFrameAxis : ∀ tip, (frames tip).o=d8CircleRadial tip)
    (hFrameRadius : ∀ tip, (frames tip).ρ=ρ),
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
    D7CircleBudget q ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ (D.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ))∈curvedCut b χ) →
    (∀ (tip : Bool) (j : Fin 24),
      AEStronglyMeasurable (fun s : ℝ =>
        actualD7CircleDelta q ρ a b d χ chart φ (!tip) (decide (circle tip=1))
          (((frames tip).analyticSource (.inl j)).point s))
        (volume.restrict ((frames tip).analyticSource (.inl j)).support)) ∧
    (∀ (tip : Bool) (j : Fin 24), ∀ᵐ s ∂volume.restrict ((frames tip).support (.inl j)),
      ‖actualD7CircleDelta q ρ a b d χ chart φ (!tip) (decide (circle tip=1))
        ((frames tip).point (.inl j) s)‖≤d8ActualNativeCircleJumpCap Q C δ Kmax Lcap/(q*ρ^2)) := by
  obtain ⟨η,hη,HCut⟩ := exists_actual_d7_upper_cut_finite C E hE
  refine ⟨η,hη,?_⟩
  intro Xr d ρ δ Kmax Lcap M dlo dhi p χ chart Lc F₁ F₂ Q n hn hX hp hχ hd hda D DC HT HS
    hL hρ hρb hρR hρS hU hρ₁ hε hM hdhi hC₁ hCutρ hSmall hRadius frames circle
    hFrameTip hFrameAxis hFrameRadius a b ε q G K κ φ hB hBranch hAxis
  have hCut := HCut p Xr χ hp hX hχ ρ hρ hRadius
  refine ⟨?_,?_⟩
  · intro tip j
    have ht : (frames tip).chart.tip=d8CircleCenter (p 0) (p 1) (!(!tip)) := by
      simpa only [Bool.not_not] using hFrameTip tip
    have hv : (frames tip).o=d8CircleRadial (!(!tip)) := by
      simpa only [Bool.not_not] using hFrameAxis tip
    exact actual_d7_native_circle_delta_aestronglyMeasurable Q n hn hE hX hp hχ hd hda D DC HT HS
      hL hρ hρb hρR hρS hU hρ₁ hε hM hdhi hC₁ hCutρ hSmall hCut
      (!tip) (decide (circle tip=1)) (frames tip) ht hv (hFrameRadius tip) hB hBranch hAxis j
  · intro tip j
    have ht : (frames tip).chart.tip=d8CircleCenter (p 0) (p 1) (!(!tip)) := by
      simpa only [Bool.not_not] using hFrameTip tip
    have hv : (frames tip).o=d8CircleRadial (!(!tip)) := by
      simpa only [Bool.not_not] using hFrameAxis tip
    have hb := actual_d7_native_circle_delta_bound Q n hn hE hX hp hχ hd hda D DC HT HS
      hL hρ hρb hρR hρS hU hρ₁ hε hM hdhi hC₁ hCutρ hSmall hCut
      (!tip) (frames tip) (circle tip) ht hv (hFrameRadius tip) hB hBranch hAxis j
    simpa only [mul_div_assoc,d8ActualNativeCircleJumpCap,G,K] using hb

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualNativeCircleJumpCap_nonneg
#print axioms Nuttall.DeficitI.exists_actual_d7_native_circle_jump_fields
