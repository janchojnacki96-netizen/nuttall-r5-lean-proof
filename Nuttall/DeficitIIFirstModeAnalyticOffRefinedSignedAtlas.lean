import Nuttall.DeficitIIFirstModeAnalyticOffNative
import Nuttall.DeficitIIFirstModeSignedNativeHeight

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot MeasureTheory HomogeneousRow
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Analyticity on the literal refined source used by the signed
horizontal integral, retaining the old cut and both Airy interfaces
in the excluded set. -/
theorem firstMode_stopped_H_analytic_off_refined_signed_atlas
    (stop : D10ActualStoppedContour) (F₁ F₂ : Bool → ℂ → ℂ)
    {q p : ℕ} (hq : 0 < q) (c : Fin p→ℂ)
    {a b u h R lam d ε ρ M Xr L η B Gcap dloU dhiU dloL dhiL μ : ℝ} {χ : ℝ→ℝ} {Lu Ll : ℂ→ℂ} {W : Set ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) Lu stop.Q.R stop.Q.S dloU dhiU stop.Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) Ll stop.Q.R stop.Q.S dloL dhiL stop.Q.K)
    (CU : Chart stop.Q (cartPoint a b) (stop.F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (CL : Chart stop.Q (cartPoint a (-b)) (stop.F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1))
    (hFU : stop.F true = fun z => Lu (z-cartPoint a b))
    (hFL : stop.F false = fun z => Ll (z-cartPoint a (-b)))
    (hTip : ∀ t : Bool, (stop.E t).chart.tip=cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (stop.E t).ρ=ρ)
    (hρ : 0 < ρ) (hb : 0 < b) (hu : 0 < u) (hM : 1 < M)
    (hdhiU : 0 < dhiU) (hdhiL : 0 < dhiL) (hCU : 2*dhiU ≤ stop.Q.C₁) (hCL : 2*dhiL ≤ stop.Q.C₁)
    (hρR : 2*ρ ≤ stop.Q.R) (hρS : stop.Q.U*(2*ρ) ≤ stop.Q.S) (hSmall : stop.Q.K*(2*ρ) ≤ stop.Q.V⁻¹/8)
    (hμ : 0 < μ) (hAxis : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re) (hOutSmall : stop.Q.K*(2*ρ)<μ/stop.Q.V)
    (hCut : stop.Q.C₁*ρ < stop.Q.S)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), DL.Z (conj z)=conj (DU.Z z))
    (hRight : ∀ y∈Ioo (-b) b, a<χ y) (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (Z₁ : Bool → ℂ → ℂ)
    (C : ∀ tip : Bool, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (stop.E tip).chart.Z (Z₁ tip) (sideSign tip))
    (Mlip : Bool → D8StoppedLipParent → CauchyAnalyticSource) (RR : D8StoppedArcRefinement Mlip)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier stop.E false bank ∪ d8StoppedCollarCarrier stop.E true bank) ∪
        ⋃ i, (Mlip bank i).closedSource)
    (hρmax : ρ ∈ Ioc 0 stop.Q.ρmax) (hρb : ρ < b) (hC₁ : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hPad : stop.Q.V*(stop.Q.c₁*ρ) ≤ d8AxisFixedWidth stop.Q)
    (hWidth : stop.Q.c₁*ρ ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hMOuter : max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m)) < M)
    (hAxisK : ∀ (tip : Bool) t, t ∈ Icc 0 stop.Q.S → (stop.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hTiny : stop.Q.V*(2*(stop.Q.C₁*ρ)) < stop.Q.my*stop.Q.t₀)
    (hOffset : stop.Q.V*(stop.Q.c₁*ρ)+stop.Q.V*((stop.Q.V*(stop.Q.c₁*ρ))/stop.Q.my) ≤ stop.Q.η)
    (hCentral :
      ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q <
        -((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im-4*d8AxisFixedWidth stop.Q)
    (hh : 0 < h) (hd : 0 < d) (haPhys : a = u-h)
    (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hInt : Integrable (firstModeSourceDensity q p a b d ε χ c))
    {w : ℂ} (hIm : w.im ≠ 0)
    (hOff : w ∉
      ((⋃ k, (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents stop.E Mlip RR) k).closedSource) ∪
        range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces DL stop.Q.C₁ ρ ∪ d8InternalAirySectorInterfaces DU stop.Q.C₁ ρ))
    (ell : ℂ) (j : Fin 2) :
    let yL := d8ActualStoppedLensSeam stop.E stop.Q false
    let yU := d8ActualStoppedLensSeam stop.E stop.Q true
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
    yL < yU →
    (∀ y ∈ Icc yL yU, y ∈ Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y| ≤ (max (stop.Q.c₁/stop.Q.m) 1)*ρ) →
    (∀ y ∈ Icc yL yU, ∀ bank : Bool, cartPoint (g bank y) y ∈ Lip bank) →
    (∀ (tip bank : Bool), (if tip then yU < w.im else w.im < yL) →
      (stop.E tip).ρ ≤ ‖w-(stop.E tip).chart.tip‖ →
      d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F tip w →
      (stop.F tip w).arg = endpointSignedLipAngle tip bank (lensTurnAngleAtSq ρ stop.Q.c₁ stop.Q.C₁) (‖stop.F tip w‖^2) →
      w ∈ Lip bank) →
    (w.im ∈ Icc yL yU → ContinuousAt (g false) w.im ∧ ContinuousAt (g true) w.im ∧ ContinuousAt χ w.im) →
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro yL yU g hOrder hDisp hRail hAng hCont
  have hp := (firstMode_off_refined_native_iff_off_parent stop.E Mlip RR
    (range (physicalMomentPoint a b χ)) (d8InternalAirySectorInterfaces DU stop.Q.C₁ ρ)
    (d8InternalAirySectorInterfaces DL stop.Q.C₁ ρ) w).mp hOff
  have hPar : w ∉ ⋃ k, (d8StoppedContourSource stop.E Mlip k).closedSource :=
    fun hw => hp (Or.inl (Or.inl hw))
  have hSrc : w ∉ range (physicalMomentPoint a b χ) :=
    fun hw => hp (Or.inl (Or.inr hw))
  have hBadU : w ∉ d8InternalAirySectorInterfaces DU stop.Q.C₁ ρ :=
    fun hw => hp (Or.inr (Or.inr hw))
  have hBadL : w ∉ d8InternalAirySectorInterfaces DL stop.Q.C₁ ρ :=
    fun hw => hp (Or.inr (Or.inl hw))
  exact firstMode_stopped_H_analytic_off_native_original_internal stop F₁ F₂ hq c DU DL CU CL
    hFU hFL hTip hRadius hρ hb hu hM hdhiU hdhiL hCU hCL hρR hρS hSmall hμ hAxis
    hOutSmall hCut hInv hRight hEven Z₁ C Mlip Lip hLip hρmax hρb hC₁ hPad hWidth
    hMOuter hAxisK hTiny hOffset hCentral hh hd haPhys hb₂ hDegree HS hInt
    hIm hPar hSrc hBadU hBadL ell j hOrder hDisp hRail hAng hCont

end
end Nuttall.DeficitII
