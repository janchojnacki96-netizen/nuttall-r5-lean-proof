import Nuttall.DeficitIActualStoppedHBothDisksAnalyticOffInternal
import Nuttall.DeficitIActualStoppedHExteriorAnalyticOffNative

namespace Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot MeasureTheory HomogeneousRow
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 4000000 in
/-- Off the literal native carrier, old source and actual internal Airy
interfaces at nonreal height, the same stopped H is locally analytic.
Exterior geometric inputs state actual same-bank angular/native and
middle/splice incidence, not prior continuity of H. The two disk
pieces have the same unmodified coefficient and ell. -/
theorem actual_stopped_H_analytic_off_native_original_internal
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam δ Kmax ρ M Xr L dloU dhiU dloL dhiL μ : ℝ} {χ : ℝ→ℝ} {Lu Ll : ℂ→ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) Lu Q.R Q.S dloU dhiU Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) Ll Q.R Q.S dloL dhiL Q.K)
    (CU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (CL : Chart Q (cartPoint a (-b)) (F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1))
    (hFU : F true = fun z => Lu (z-cartPoint a b))
    (hFL : F false = fun z => Ll (z-cartPoint a (-b)))
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (E t).ρ=ρ)
    (hρ : 0 < ρ) (hb : 0 < b) (hu : 0 < u) (hM : 1 < M)
    (hdhiU : 0 < dhiU) (hdhiL : 0 < dhiL) (hCU : 2*dhiU ≤ Q.C₁) (hCL : 2*dhiL ≤ Q.C₁)
    (hρR : 2*ρ ≤ Q.R) (hρS : Q.U*(2*ρ) ≤ Q.S) (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8)
    (hμ : 0 < μ) (hAxis : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re) (hOutSmall : Q.K*(2*ρ)<μ/Q.V)
    (hCut : Q.C₁*ρ < Q.S)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), DL.Z (conj z)=conj (DU.Z z))
    (hRight : ∀ y∈Ioo (-b) b, a<χ y) (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (FZ₁ : Bool→ℂ→ℂ)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (FZ₁ t) (LensHorizontalOverlap.sideSign t))
    (Mlip : Bool→D8StoppedLipParent→CauchyAnalyticSource) (Lip : Bool→Set ℂ)
    (hLip : ∀ right, Lip right =
      (d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
        ⋃ i, (Mlip right i).closedSource)
    (hRhoSmall : ρ ∈ Ioc 0 Q.ρmax) (hρb : ρ<b) (hC₁ : 2*Q.c₁≤Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ) ≤ d8AxisFixedWidth Q) (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hMOuter : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < M)
    (hAxisK : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    {w : ℂ} (hIm : w.im≠0)
    (hOff : w∉⋃ k, (d8StoppedContourSource E Mlip k).closedSource)
    (hSrc : w∉range (physicalMomentPoint a b χ))
    (hBadU : w∉d8InternalAirySectorInterfaces DU Q.C₁ ρ)
    (hBadL : w∉d8InternalAirySectorInterfaces DL Q.C₁ ρ)
    (ell : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    ContinuousOn χ (Icc (-b) b) →
    128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q τ d)) →
    (∀ y ∈ Icc yL yU, y ∈ Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    (∀ y ∈ Icc yL yU, ∀ side : Bool, cartPoint (g side y) y∈Lip side) →
    (∀ (tip right : Bool), (if tip then yU < w.im else w.im < yL) →
      (E tip).ρ ≤ ‖w-(E tip).chart.tip‖ → d8ActualStoppedEndpointChartRegion E Q F tip w →
      (F tip w).arg=endpointSignedLipAngle tip right (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (‖F tip w‖^2) →
      w∈Lip right) →
    (∀ hy : w.im ∈ Icc yL yU,
      ContinuousAt (g false) w.im ∧ ContinuousAt (g true) w.im ∧ ContinuousAt χ w.im ∧
      ((w.im ∈ Ioo yL yU ∧ (∀ᶠ y in 𝓝 w.im, g false y < χ y ∧ χ y < g true y)) ∨
        (∀ᶠ y in 𝓝 w.im, ∃ l r : ℝ, l<0 ∧ 0<r ∧ g false y=χ y+l ∧ g true y=χ y+r ∧
          ∀ e : ℝ, e≠l → e≠0 → e≠r → let z := shiftedPoint χ y e
            (∀ tip : Bool, (E tip).ρ≤‖z-(E tip).chart.tip‖) →
            H z=d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
              (openedGraphLipRegion (g false) (g true) χ z) z))) →
    AnalyticAt ℂ (fun z => (H z).ofLp j) w := by
  intro ε d H yL yU g HT HS hχ ha hg hMid hRail hContact hMiddle
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  have hCases := actual_stopped_H_off_carrier_physical_cases E Q Mlip Lip χ
    hLip hTip hRadius hρb hb hEnds hOff hSrc hOrder (fun y hy => ⟨(hMid y hy).1,hRail y hy⟩)
  rcases hCases with ⟨tip,hIn,hO⟩|⟨hDisk,_⟩
  · have hBad : if tip then w∉d8InternalAirySectorInterfaces DU Q.C₁ ρ
        else w∉d8InternalAirySectorInterfaces DL Q.C₁ ρ := by
      cases tip
      · exact hBadL
      · exact hBadU
    exact actual_stopped_H_both_disks_analytic_off_original_and_internal E Q F F₁ F₂
      (h:=h) (R:=R) (lam:=lam) hq τ hX c DU DL CU CL hFU hFL hTip hRadius
      hρ hb hu hM hdhiU hdhiL hCU hCL hρR hρS hSmall hμ hAxis hOutSmall hCut hInv hRight hEven
      tip hIm hSrc hIn hO hBad ell j HT HS ha hg
  · exact actual_stopped_H_exterior_analytic_off_native E Q F F₁ F₂ FZ₁
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c C hRhoSmall hC₁ hb hu Mlip
      hPad hWidth hOrder hMOuter hAxisK hDisk HT HS hχ hEnds hRight Lip hLip hOff hSrc hIm ell j
      hMid rfl ha hg hContact (fun hy => by
        obtain ⟨hL,hR,hC,hG⟩ := hMiddle hy
        exact ⟨hL,hR,hC,hRail _ hy,hG⟩)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_analytic_off_native_original_internal
