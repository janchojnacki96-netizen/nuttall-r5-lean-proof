import Nuttall.DeficitIIFirstModeD9CircleBankLpSignedAtlas
import Nuttall.DeficitIIFirstModeCircleActualBankJumpL2

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot MeasureTheory HomogeneousRow
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology Matrix ComplexConjugate
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 6500000 in
/-- The actual L² criterion and the exact signed trace are composed
on the common physical atlas, at the same radius and normalization. -/
theorem firstMode_circle_literal_banks_L2_and_jump_from_signed_atlas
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
    (hc : circle tip=1 ∨ circle tip= -1) :
    let i : FirstModeArc stop := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource stop i
    let V := (volume : Measure ℝ).restrict A.support
    let H := firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c (upperVerticalGConstant a u h R lam ε)
    let P := fun (side : Bool) v s =>
      d10StoppedProbe circle kind (if side then 1 else -1) v i s
    let F := ⋃ k, d8AugmentedHeightParentCarrier stop.E stop.N stop.R D stop.Q.C₁ b χ k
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
    (∀ side, ∀ᵐ s ∂V, ∀ᶠ v in 𝓝[>] (0:ℝ), P side v s∉F) →
    ∃ bank : Bool → ℝ → D8Row,
      (∀ side, MemLp (bank side) 2 V) ∧
      (∀ side, ∀ᵐ s ∂V, Tendsto (fun v => (H (P side v s)).ofLp)
        (𝓝[>] (0:ℝ)) (𝓝 ((bank side s).ofLp))) ∧
      (∀ᵐ s ∂V, bank true s = d8RowMul (bank false s)
        (1+(firstModeStoppedCircleJump stop q a b u h R lam d ε χ
          tip (decide (circle tip=1)) (A.point s)-1))) := by
  intro i A V H P F yL yU g hOrder hDisp hRail hAng hCont hClear
  have hedge : ε^8 < stop.Q.R := by linarith only [hρ,hρR]
  have hAU : ∀ t∈Icc 0 stop.Q.S, DU.Z (-(t:ℂ))∈curvedCut b χ := by
    intro t ht
    simpa only [hInverseU] using hAxisK true t ht
  have hAL : ∀ t∈Icc 0 stop.Q.S, DL.Z (-(t:ℂ))∈curvedCut b χ := by
    intro t ht
    simpa only [hInverseL] using hAxisK false t ht
  have DC : Chart stop.Q (cartPoint a b) (stop.F true) (F₁ true) (F₂ true)
      (stop.E true).chart.Z DU.Z₁ 1 := by
    simpa only [hInverseU] using CUp
  have hTipU : (stop.E true).chart.tip=cartPoint a b := by simpa only [if_true] using hTip true
  have hTipL : (stop.E false).chart.tip=cartPoint a (-b) := by
    simpa only [Bool.false_eq_true,if_false] using hTip false
  have hB : ∀ t, (stop.E t).ρ ≤ b := fun t => (hRadius t).trans_le hρb.le
  apply firstMode_circle_literal_banks_and_jump_of_L2_criterion (h:=h) (R:=R) (lam:=lam)
    stop c HS hd hu hInt DU DL CUp CLow hTipL hInverseL hInverseU hCUphys hCLphys
    hq hdhiU hdhiL hCU hCL hM hInvPhys (fun y hy => hEven y ⟨hy.1.le,hy.2.le⟩)
    hρR hρS hSmall hAU hAL hρ hRadius hedge hWidthPhys hLower hUpper hOrder.le hSeparate hUC
    hCut hFrames hCenter hB hOneBoth hTipU tip cell child circle kind hc
  intro bank hBanks
  exact firstMode_native_circle_H_banks_memLp_of_signed_atlas stop F₁ F₂ hq c
    hTip D C hZ hF hRadius hρ hb hu hM hdhiU hdhiL hCU hCL hρR hρS hSmall hμ hAxis
    hOutSmall hCut hInv hRight hEven Lip hLip hρmax hρb hC₁ hPad hWidth
    hMOuter hAxisK hTiny hOffset hCentral hd HS hInt hOut hAxisSet DC hFrames hDX hDC hD₂
    (upperVerticalGConstant a u h R lam ε) tip cell child (hOneBoth tip) circle kind κ hκ bank
    hOrder hDisp hRail hAng hCont hClear hBanks

end
end Nuttall.DeficitII
