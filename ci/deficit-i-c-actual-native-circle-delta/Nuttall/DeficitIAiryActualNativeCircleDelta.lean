import Nuttall.DeficitINativeCircleRegularAnglePullback
import Nuttall.DeficitIAiryActualD7RegularAngles
import Nuttall.DeficitIAiryActualUpperCutFinite
import Nuttall.DeficitIAiryActualCircleDelta

/-! The actual circle jump bound transported to the native Fin 24
arclength cells, not to a newly chosen circle or an unrelated measure. -/
namespace Nuttall.DeficitI

open Complex Set Metric MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensEndpointActualExit
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Matrix.Norms.Operator ComplexConjugate Topology


noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 800000 in
/-- The finite exceptional angle set deletes only null arclength points;
the jump is the identical literal oriented field used in the H trace. -/
theorem native_circle_delta_bound_of_regular_angles
    {q ρ a b d κ ε c₀ K W M : ℝ} {χ : ℝ → ℝ} {chart φ : ℂ → ℂ}
    (lower : Bool) (F : CauchyLensEndpointAssemblyData) (orientation : ℝ)
    (hFrameTip : F.chart.tip=d8CircleCenter a b (!lower))
    (hFrameAxis : F.o=d8CircleRadial (!lower)) (hFrameRadius : F.ρ=ρ)
    (B : D7CircleBudget q ρ κ ε c₀ K W M) (bad : Set ℝ) (hBad : bad.Finite) :
    let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
    let PU := actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ
    (∀ θ∈Ico (0:ℝ) (2*Real.pi) \ bad,
      let v := γ θ
      let w := if lower then conj v else v
      v∉curvedCut b χ ∧ ContinuousAt PU w ∧
        ∃ T : D7CircleTrace q ρ κ ε c₀ K W M,
          T.Nu=actualD7OuterUnit a b d χ (deriv χ) w ∧
          T.Nl=actualD7OuterUnit a b d χ (deriv χ) (conj w) ∧
          d7CircleUpper T=PU w ∧ T.Pl=lowerParametrixReflection PU (conj w)) →
    ∀ i : Fin 24, ∀ᵐ s ∂volume.restrict (F.support (.inl i)),
      ‖actualD7CircleDelta q ρ a b d χ chart φ lower (decide (orientation=1))
        (F.point (.inl i) s)‖≤2*(d7CircleConstant c₀ K W M/(q*ρ^2)) := by
  classical
  intro γ PU hReg i
  let θ (s : ℝ) := cauchyLensCircleCut F.α F.β i.val+s/ρ
  have hAE : ∀ᵐ s ∂volume.restrict (F.support (.inl i)),
      s∈Ioo 0 (F.cellLen i) ∧ θ s∈Ico (0:ℝ) (2*Real.pi) \ bad := by
    have HH := F.cell_parameter_regular_angles_ae i bad hBad
    dsimp only at HH
    rw [hFrameRadius] at HH
    exact HH
  filter_upwards [hAE] with s hs
  let v := γ (θ s)
  let w := if lower then conj v else v
  have hPt : F.point (.inl i) s=v := by
    have HH := F.cellPoint_eq_D8_circle_at_angular_parameter a b ρ s (!lower) i
      hFrameTip hFrameAxis hFrameRadius
    cases lower <;> exact HH
  have hPair : (if lower then conj w else w)=v := by cases lower <;> simp [w]
  have hReg' := hReg (θ s) hs.2
  change v∉curvedCut b χ ∧ ContinuousAt PU w ∧
    (∃ T : D7CircleTrace q ρ κ ε c₀ K W M,
      T.Nu=actualD7OuterUnit a b d χ (deriv χ) w ∧
      T.Nl=actualD7OuterUnit a b d χ (deriv χ) (conj w) ∧
      d7CircleUpper T=PU w ∧ T.Pl=lowerParametrixReflection PU (conj w)) at hReg'
  obtain ⟨_,_,T,hNu,hNl,hPu,hPl⟩ := hReg'
  have hΔ := actual_d7_circle_delta_eq_paired (w:=w) T lower (decide (orientation=1))
    hNu hNl hPu hPl
  rw [hPair] at hΔ
  rw [hPt,hΔ]
  exact d7_circle_jump_bound T B lower (decide (orientation=1))

set_option maxHeartbeats 1200000 in
/-- Actual D7 data on the same upper chart and physical frame give the
circle part of the D9 budget on either native tip and orientation.
Use the checked `exists_actual_d7_upper_cut_finite` to discharge
cut finiteness on its uniform small-radius range. -/
theorem actual_d7_native_circle_delta_bound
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
    (lower : Bool) (F : CauchyLensEndpointAssemblyData) (orientation : ℝ)
    (hFrameTip : F.chart.tip=d8CircleCenter (p 0) (p 1) (!lower))
    (hFrameAxis : F.o=d8CircleRadial (!lower)) (hFrameRadius : F.ρ=ρ) :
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
    ∀ i : Fin 24, ∀ᵐ s ∂volume.restrict (F.support (.inl i)),
      ‖actualD7CircleDelta q ρ a b d χ chart φ lower (decide (orientation=1))
        (F.point (.inl i) s)‖≤2*(d7CircleConstant Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G)/(q*ρ^2)) := by
  intro a b ε q G K κ φ B hBranch hAxis
  obtain ⟨bad,hBad,hGood⟩ :=
    actual_d7_circle_regular_angles Q n hn hE hX hp hχ hd hda D DC HT HS hL hρ hρb hρR hρS
      hU hρ₁ hε hM hdhi hC₁ hCutρ hSmall hCut lower hBranch hAxis
  exact native_circle_delta_bound_of_regular_angles (χ:=χ) (chart:=chart) (φ:=φ)
    lower F orientation hFrameTip hFrameAxis hFrameRadius B bad hBad hGood

end

#print axioms Nuttall.DeficitI.native_circle_delta_bound_of_regular_angles
#print axioms Nuttall.DeficitI.actual_d7_native_circle_delta_bound

end Nuttall.DeficitI
