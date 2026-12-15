import Nuttall.DeficitIIFirstModeAnalyticOffRefinedSignedAtlas

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot MeasureTheory HomogeneousRow
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology Matrix ComplexConjugate
noncomputable section

/-- Recenter the same inverse certificate and collar chart along an exact
equality of endpoints. No new inverse, coordinates, or Airy sectors are chosen. -/
theorem firstMode_recenter_signed_inverse_chart
    (Q : Scales) {A A' : ℂ} {Lc F F₁ F₂ : ℂ → ℂ}
    {dlo dhi σ ρ : ℝ} (hA : A = A')
    (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ σ) :
    ∃ D' : PhysicalEndpointInverseCertificate A' Lc Q.R Q.S dlo dhi Q.K,
      Chart Q A' F F₁ F₂ D'.Z D'.Z₁ σ ∧
      D'.Z = D.Z ∧ D'.Z₁ = D.Z₁ ∧
      d8InternalAirySectorInterfaces D' Q.C₁ ρ = d8InternalAirySectorInterfaces D Q.C₁ ρ := by
  subst A'
  exact ⟨D,C,rfl,rfl,rfl⟩


set_option maxHeartbeats 3200000 in
/-- Analyticity from inverse charts already centered on the exact stopped
endpoints, with unchanged excluded Airy interfaces. -/
theorem firstMode_stopped_H_analytic_off_same_signed_charts
    (stop : D10ActualStoppedContour) (F₁ F₂ : Bool → ℂ → ℂ)
    {q p : ℕ} (hq : 0 < q) (c : Fin p→ℂ)
    {a b u h R lam d ε ρ M Xr L η B Gcap dloU dhiU dloL dhiL μ : ℝ} {χ : ℝ→ℝ} {Lc : Bool → ℂ→ℂ} {W : Set ℂ}
    (hTip : ∀ t : Bool, (stop.E t).chart.tip=cartPoint a (if t then b else -b))
    (D : ∀ tip, PhysicalEndpointInverseCertificate (stop.E tip).chart.tip
      (Lc tip) stop.Q.R stop.Q.S (if tip then dloU else dloL)
      (if tip then dhiU else dhiL) stop.Q.K)
    (C : ∀ tip, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (stop.E tip).chart.Z = (D tip).Z)
    (hF : ∀ tip, stop.F tip = fun z => Lc tip (z-(stop.E tip).chart.tip))
    (hRadius : ∀ t : Bool, (stop.E t).ρ=ρ)
    (hρ : 0 < ρ) (hb : 0 < b) (hu : 0 < u) (hM : 1 < M)
    (hdhiU : 0 < dhiU) (hdhiL : 0 < dhiL) (hCU : 2*dhiU ≤ stop.Q.C₁) (hCL : 2*dhiL ≤ stop.Q.C₁)
    (hρR : 2*ρ ≤ stop.Q.R) (hρS : stop.Q.U*(2*ρ) ≤ stop.Q.S) (hSmall : stop.Q.K*(2*ρ) ≤ stop.Q.V⁻¹/8)
    (hμ : 0 < μ) (hAxis : μ*‖(D true).Z₁ 0‖≤(-(D true).Z₁ 0).re) (hOutSmall : stop.Q.K*(2*ρ)<μ/stop.Q.V)
    (hCut : stop.Q.C₁*ρ < stop.Q.S)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), (D false).Z (conj z)=conj ((D true).Z z))
    (hRight : ∀ y∈Ioo (-b) b, a<χ y) (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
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
      (d8InternalAirySectorInterfaces (D false) stop.Q.C₁ (stop.E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) stop.Q.C₁ (stop.E true).ρ))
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
  have hU : (stop.E true).chart.tip = cartPoint a b := by simpa only [if_true] using hTip true
  have hL : (stop.E false).chart.tip = cartPoint a (-b) := by simpa only [if_false] using hTip false
  obtain ⟨DU, CU, hUZ, hUZ₁, hUA⟩ :=
    firstMode_recenter_signed_inverse_chart stop.Q (ρ:=ρ) hU (D true) (C true)
  obtain ⟨DL, CL, hLZ, _, hLA⟩ :=
    firstMode_recenter_signed_inverse_chart stop.Q (ρ:=ρ) hL (D false) (C false)
  have C' : ∀ tip, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (stop.E tip).chart.Z (D tip).Z₁ (sideSign tip) := by
    intro tip
    simpa only [hZ] using C tip
  exact firstMode_stopped_H_analytic_off_refined_signed_atlas stop F₁ F₂ hq c
    DU DL (by simpa only [sideSign] using CU) (by simpa only [sideSign] using CL)
    (by simpa only [hU] using hF true) (by simpa only [hL] using hF false)
    hTip hRadius hρ hb hu hM hdhiU hdhiL hCU hCL hρR hρS hSmall hμ
    (by simpa only [hUZ₁] using hAxis) hOutSmall hCut
    (by simpa only [hLZ,hUZ] using hInv) hRight hEven
    (fun tip => (D tip).Z₁) C' Mlip RR Lip hLip hρmax hρb hC₁ hPad hWidth
    hMOuter hAxisK hTiny hOffset hCentral hh hd haPhys hb₂ hDegree HS hInt hIm
    (by simpa only [hLA,hUA,hRadius] using hOff) ell j hOrder hDisp hRail hAng hCont

end
end Nuttall.DeficitII
