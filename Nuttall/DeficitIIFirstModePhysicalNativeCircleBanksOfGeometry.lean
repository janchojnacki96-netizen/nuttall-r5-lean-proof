import Nuttall.DeficitIIFirstModeActualNativeCircleBankJumpL2
import Nuttall.DeficitIIFirstModeCircleSequenceBankPair

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot MeasureTheory HomogeneousRow
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph LensPhysicalOrientation LensHorizontalOverlap
open RightStripBoundary
open scoped Topology Matrix ComplexConjugate
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 6500000 in
/-- Provide the live circle cases to the whole native bank family
by deriving the coordinate traces from the actual physical charts. -/
theorem firstMode_physical_native_circle_bank_pair_of_actual_geometry
    (stop : D10ActualStoppedContour) (F₁ F₂ : Bool → ℂ → ℂ)
    {q p : ℕ} (hq : 0 < q) (c : Fin p→ℂ)
    {a b u h R lam d ε M Xr L η B Gcap dloU dhiU dloL dhiL μ : ℝ} {χ χ₂ : ℝ→ℝ} {Lc : Bool → ℂ→ℂ} {W : Set ℂ}
    (hTip : ∀ t : Bool, (stop.E t).chart.tip=cartPoint a (if t then b else -b))
    (D : ∀ tip, PhysicalEndpointInverseCertificate (stop.E tip).chart.tip
      (Lc tip) stop.Q.R stop.Q.S (if tip then dloU else dloL)
      (if tip then dhiU else dhiL) stop.Q.K)
    (C : ∀ tip, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (stop.E tip).chart.Z = (D tip).Z)
    (hF : ∀ tip, stop.F tip = fun z => Lc tip (z-(stop.E tip).chart.tip))
    (hRadius : ∀ t : Bool, (stop.E t).ρ=(ε^8))
    (hρ : 0 < (ε^8)) (hb : 0 < b) (hu : 0 < u) (hM : 1 < M)
    (hdhiU : 0 < dhiU) (hdhiL : 0 < dhiL) (hCU : 2*dhiU ≤ stop.Q.C₁) (hCL : 2*dhiL ≤ stop.Q.C₁)
    (hρR : 2*(ε^8) ≤ stop.Q.R) (hρS : stop.Q.U*(2*(ε^8)) ≤ stop.Q.S) (hSmall : stop.Q.K*(2*(ε^8)) ≤ stop.Q.V⁻¹/8)
    (hμ : 0 < μ) (hAxis : μ*‖(D true).Z₁ 0‖≤(-(D true).Z₁ 0).re) (hOutSmall : stop.Q.K*(2*(ε^8))<μ/stop.Q.V)
    (hCut : stop.Q.C₁*(ε^8) < stop.Q.S)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), (D false).Z (conj z)=conj ((D true).Z z))
    (hRight : ∀ y∈Ioo (-b) b, a<χ y) (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier stop.E false bank ∪ d8StoppedCollarCarrier stop.E true bank) ∪
        ⋃ i, (stop.N bank i).closedSource)
    (hρmax : (ε^8) ∈ Ioc 0 stop.Q.ρmax) (hρb : (ε^8) < b) (hC₁ : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hPad : stop.Q.V*(stop.Q.c₁*(ε^8)) ≤ d8AxisFixedWidth stop.Q)
    (hWidth : stop.Q.c₁*(ε^8) ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hMOuter : max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m)) < M)
    (hAxisK : ∀ (tip : Bool) t, t ∈ Icc 0 stop.Q.S → (stop.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hTiny : stop.Q.V*(2*(stop.Q.C₁*(ε^8))) < stop.Q.my*stop.Q.t₀)
    (hOffset : stop.Q.V*(stop.Q.c₁*(ε^8))+stop.Q.V*((stop.Q.V*(stop.Q.c₁*(ε^8)))/stop.Q.my) ≤ stop.Q.η)
    (hCentral :
      ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q <
        -((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im-4*d8AxisFixedWidth stop.Q)
    (hd : 0 < d)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*(ε^8))) (firstModeLogDomain d) W)
    (hInt : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hOut : ∀ t : Bool, (stop.E t).o=if t then I else -I)
    (hAxisSet : ∀ tip : Bool, curvedCut b χ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) stop.Q.C₁ (stop.E tip).ρ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ)
    (hFrames : Disjoint (stop.E true).closedEnvelope (stop.E false).closedEnvelope)
    (hDX : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents stop.E stop.N stop.R (Sum.inl (tip,.inl cell))).count)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    {LU LL : ℂ → ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) LU stop.Q.R stop.Q.S dloU dhiU stop.Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) LL stop.Q.R stop.Q.S dloL dhiL stop.Q.K)
    (CUp : Chart stop.Q (cartPoint a b) (stop.F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (CLow : Chart stop.Q (cartPoint a (-b)) (stop.F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1))
    (hInverseU : (stop.E true).chart.Z = DU.Z)
    (hInverseL : (stop.E false).chart.Z = DL.Z)
    (hCUphys : stop.F true = fun z => LU (z-cartPoint a b))
    (hCLphys : stop.F false = fun z => LL (z-cartPoint a (-b)))
    (hInvPhys : ∀ᶠ z in 𝓝 (0:ℂ), DL.Z (conj z)=conj (DU.Z z))
    (hWidthPhys : ε^8 < d8AxisFixedWidth stop.Q)
    (hLower : (stop.E false).chart.tip.im ≤ ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im)
    (hUpper : ((stop.E true).chart.Z (-(stop.Q.t₀:ℂ))).im ≤ (stop.E true).chart.tip.im)
    (hSeparate : ∀ t : Bool, 2*ε^8 < ‖(stop.E t).chart.tip-(stop.E (!t)).chart.tip‖)
    (hUC : stop.Q.U < stop.Q.C₁)
    (hCenter : ∀ t : Bool, (stop.E t).chart.tip = d8CircleCenter a b t)
    (hOneBoth : ∀ t : Bool, ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(stop.E t).chart.tip‖=(stop.E t).ρ}={z})
    (hc : circle tip=1 ∨ circle tip= -1)
    {dloG dhiG Xg ρg R₀ speed count : ℝ} {pv : PhaseParameterVector} {Q : Scales}
    (J : D10ActualNativeGeometry Q dloG dhiG Xg ρg R₀ speed count pv circle)
    (hStop : stop = J.contour)
    (hKind : kind = fun _ => d8StoppedLipParent_direction)
    (hNativeRad : ∀ bank t z, z∈d8StoppedNativeBankCarrier stop.E stop.N bank →
      (stop.E t).ρ ≤ ‖z-(stop.E t).chart.tip‖) :
    let i : FirstModeArc stop := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource stop i
    let V := (volume : Measure ℝ).restrict A.support
    let H := firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c (upperVerticalGConstant a u h R lam ε)
    let P := fun (side : Bool) v s =>
      d10StoppedProbe circle kind (if side then 1 else -1) v i s
    let yL := d8ActualStoppedLensSeam stop.E stop.Q false
    let yU := d8ActualStoppedLensSeam stop.E stop.Q true
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q (ε^8) χ
    yL < yU →
    (∀ y ∈ Icc yL yU, y ∈ Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y| ≤ (max (stop.Q.c₁/stop.Q.m) 1)*(ε^8)) →
    (∀ y ∈ Icc yL yU, ∀ bank : Bool, cartPoint (g bank y) y ∈ Lip bank) →
    (∀ (w : ℂ) (tip bank : Bool), (if tip then yU < w.im else w.im < yL) →
      (stop.E tip).ρ ≤ ‖w-(stop.E tip).chart.tip‖ →
      d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F tip w →
      (stop.F tip w).arg = endpointSignedLipAngle tip bank (lensTurnAngleAtSq (ε^8) stop.Q.c₁ stop.Q.C₁) (‖stop.F tip w‖^2) →
      w ∈ Lip bank) →
    (∀ y∈Icc yL yU, ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧ ContinuousAt χ y) →
    ∃ Hp Hm : ℝ → D8Row,
      FirstModeNativeSequenceBankPair stop circle kind κ H i
        (firstModePhysicalNativeJumpFamily stop q a b u h R lam d ε χ circle i)
        Hp Hm := by
  intro i A V H P yL yU g hOrder hDisp hRail hAng hCont
  obtain ⟨bank,hLp,hTrace,hJump⟩ :=
    firstMode_actual_native_geometry_circle_banks_L2_and_jump
      (h:=h) (R:=R) (lam:=lam) stop F₁ F₂ hq c hTip D C hZ hF hRadius hρ hb hu hM
      hdhiU hdhiL hCU hCL hρR hρS hSmall hμ hAxis hOutSmall hCut hInv hRight hEven
      Lip hLip hρmax hρb hC₁ hPad hWidth hMOuter hAxisK hTiny hOffset hCentral hd HS hInt
      hOut hAxisSet hFrames hDX hDC hD₂ tip cell child circle kind κ hκ DU DL CUp CLow
      hInverseU hInverseL hCUphys hCLphys hInvPhys hWidthPhys hLower hUpper hSeparate hUC
      hCenter hOneBoth hc J hStop hKind hNativeRad hOrder hDisp hRail hAng hCont
  exact ⟨bank true,bank false,firstMode_native_circle_sequence_pair_of_coordinate_banks
    stop q a b u h R lam d ε χ circle kind κ hκ H tip cell child bank hLp hTrace hJump⟩

end
end Nuttall.DeficitII
