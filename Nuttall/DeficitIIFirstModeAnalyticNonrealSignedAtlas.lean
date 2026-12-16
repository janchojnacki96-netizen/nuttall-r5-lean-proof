import Nuttall.DeficitIIFirstModeBothDisksAnalytic
import Nuttall.DeficitIIFirstModeOuterActiveLogDomain
import Nuttall.DeficitIIFirstModeStrictEndpointAnalytic
import Nuttall.DeficitIIFirstModeMiddleNonrealAnalytic
import Nuttall.DeficitIIFirstModePhysicalSeamNonrealAnalytic
import Nuttall.DeficitIIFirstModeSignedNativeHeight
import Nuttall.DeficitIIFirstModeAnalyticOffSameSignedCharts
import Nuttall.DeficitIActualStoppedHOffCarrierPhysicalCases

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot MeasureTheory HomogeneousRow
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 4000000 in
/-- Analyticity of the literal first-mode row at nonreal points off the
stopped sources, original cut and true internal sector interfaces.
The input incidences and continuity concern only the physical atlas;
no analyticity of the row or log-domain membership is assumed. -/
theorem firstMode_stopped_H_analytic_off_native_original_internal_nonreal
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
    (Mlip : Bool → D8StoppedLipParent → CauchyAnalyticSource) (Lip : Bool → Set ℂ)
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
    (hd : 0 < d)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hInt : Integrable (firstModeSourceDensity q p a b d ε χ c))
    {w : ℂ} (hIm : w.im ≠ 0)
    (hOff : w ∉ ⋃ k, (d8StoppedContourSource stop.E Mlip k).closedSource)
    (hSrc : w ∉ range (physicalMomentPoint a b χ))
    (hBadU : w ∉ d8InternalAirySectorInterfaces DU stop.Q.C₁ ρ)
    (hBadL : w ∉ d8InternalAirySectorInterfaces DL stop.Q.C₁ ρ)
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
  have hDom (hAct : d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ w ≠ none) :
      w ∈ firstModeLogDomain d :=
    firstMode_stopped_outer_activeLabel_mem_logDomain stop F₁ F₂ Z₁ C hρ hC₁ hMOuter hAxisK HS hDisp hAct
  have hNoLip (bank : Bool) : w ∉ Lip bank := by
    intro hm
    apply hOff
    rw [d8StoppedContour_closedSources_eq stop.E Mlip Lip hLip]
    exact Or.inr (mem_iUnion_of_mem bank hm)
  rcases actual_stopped_H_off_carrier_physical_cases stop.E stop.Q Mlip Lip χ
    hLip hTip hRadius hρb hb ⟨HS.graph.left_end,HS.graph.right_end⟩ hOff hSrc hOrder.le
    (fun y hy => ⟨(hDisp y hy).1,hRail y hy⟩) with ⟨tip,hIn,hOther⟩ | ⟨hDisk,hExt⟩
  · have hBad : if tip then w∉d8InternalAirySectorInterfaces DU stop.Q.C₁ ρ
      else w∉d8InternalAirySectorInterfaces DL stop.Q.C₁ ρ := by
      cases tip
      · exact hBadL
      · exact hBadU
    exact firstMode_stopped_H_both_disks_analytic_off_internal stop F₁ F₂ hq c DU DL CU CL hFU hFL hTip
      hRadius hρ hb hu hM hdhiU hdhiL hCU hCL hρR hρS hSmall hμ hAxis hOutSmall hCut hInv hRight hEven
      tip hIm hSrc hIn hOther hBad ell j HS hd hInt
  rcases hExt with ⟨tip,hAt⟩ | ⟨hMid,hχ,hg⟩
  · apply firstMode_stopped_H_analyticAt_strict_endpoint stop F₁ F₂ Z₁ tip (C tip)
      hρmax hC₁ hPad hWidth hOrder.le hAt hDisk hu hd HS c ell hInt hSrc hIm (hAxisK tip) ?_ ?_ j
    · exact fun bank hChart hArg => hNoLip bank (hAng tip bank hAt (hDisk tip).le hChart hArg)
    · intro hChart
      by_cases hNone : endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ stop.Q.c₁ stop.Q.C₁)
          (stop.F tip w) = none
      · exact Or.inl hNone
      · exact Or.inr (hDom (firstMode_stopped_outer_strictEndpoint_active stop tip hOrder.le hAt hChart hNone))
  obtain ⟨hL,hU,hContχ⟩ := hCont hMid
  have hDomMid (hn : openedGraphLipRegion (g false) (g true) χ w ≠ none) :
      w ∈ firstModeLogDomain d :=
    hDom (firstMode_stopped_outer_closedMiddle_active stop hMid hn)
  have hAxisMid (t : Bool) (v : ℝ) (hv : v ∈ Icc stop.Q.t₀ stop.Q.t₁) :
      graphPoint χ ((stop.E t).chart.Z (-(v:ℂ))).im = (stop.E t).chart.Z (-(v:ℂ)) := by
    have hk := hAxisK t v ⟨stop.Q.t₀_pos.le.trans hv.1,
      hv.2.trans stop.Q.t₁_lt_S.le⟩
    change ((stop.E t).chart.Z (-(v:ℂ))).im ∈ Icc (-b) b ∧
      ((stop.E t).chart.Z (-(v:ℂ))).re = χ ((stop.E t).chart.Z (-(v:ℂ))).im at hk
    apply Complex.ext
    · simp [graphPoint,cartPoint_re, hk.2]
    · simp [graphPoint,cartPoint_im]
  have hSeam (t : Bool) (ht : w.im = d8ActualStoppedLensSeam stop.E stop.Q t) :
      AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w :=
    firstMode_stopped_H_physical_seam_analyticAt_nonreal stop F₁ F₂ Z₁ t hu hd hIm HS c ell hInt
      hSrc hDisk ht (C true) (C false) hAxisMid hρmax hC₁ hTiny hOffset hCentral hOrder j
      hL hU hContχ (hg false) hχ (hg true) hDomMid
  by_cases hl : w.im = yL
  · exact hSeam false hl
  by_cases hu' : w.im = yU
  · exact hSeam true hu'
  have hStrict : w.im ∈ Ioo yL yU := ⟨lt_of_le_of_ne hMid.1 (Ne.symm hl),lt_of_le_of_ne hMid.2 hu'⟩
  exact firstMode_stopped_H_middle_analyticAt_nonreal stop hu hd hIm HS c ell hInt
    hSrc hDisk hStrict j hL hU hContχ (hg false) hχ (hg true) hDomMid


set_option maxHeartbeats 3200000 in
/-- Analyticity on the literal refined source used by the signed
horizontal integral, retaining the old cut and both Airy interfaces
in the excluded set. -/
theorem firstMode_stopped_H_analytic_off_refined_signed_atlas_nonreal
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
    (hd : 0 < d)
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
  exact firstMode_stopped_H_analytic_off_native_original_internal_nonreal stop F₁ F₂ hq c DU DL CU CL
    hFU hFL hTip hRadius hρ hb hu hM hdhiU hdhiL hCU hCL hρR hρS hSmall hμ hAxis
    hOutSmall hCut hInv hRight hEven Z₁ C Mlip Lip hLip hρmax hρb hC₁ hPad hWidth
    hMOuter hAxisK hTiny hOffset hCentral hd HS hInt
    hIm hPar hSrc hBadU hBadL ell j hOrder hDisp hRail hAng hCont


set_option maxHeartbeats 4500000 in
theorem firstMode_stopped_H_analytic_off_same_signed_charts_nonreal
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
    (hd : 0 < d)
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
  have hL : (stop.E false).chart.tip = cartPoint a (-b) := by simpa using hTip false
  obtain ⟨DU, CU, hUZ, hUZ₁, hUA⟩ :=
    firstMode_recenter_signed_inverse_chart stop.Q (ρ:=ρ) hU (D true) (C true)
  obtain ⟨DL, CL, hLZ, _, hLA⟩ :=
    firstMode_recenter_signed_inverse_chart stop.Q (ρ:=ρ) hL (D false) (C false)
  have C' : ∀ tip, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (stop.E tip).chart.Z (D tip).Z₁ (sideSign tip) := by
    intro tip
    simpa only [hZ] using C tip
  exact firstMode_stopped_H_analytic_off_refined_signed_atlas_nonreal stop F₁ F₂ hq c
    DU DL (by simpa [sideSign] using CU) (by simpa [sideSign] using CL)
    (by simpa only [hU] using hF true) (by simpa only [hL] using hF false)
    hTip hRadius hρ hb hu hM hdhiU hdhiL hCU hCL hρR hρS hSmall hμ
    (by simpa only [hUZ₁] using hAxis) hOutSmall hCut
    (by simpa only [hLZ,hUZ] using hInv) hRight hEven
    (fun tip => (D tip).Z₁) C' Mlip RR Lip hLip hρmax hρb hC₁ hPad hWidth
    hMOuter hAxisK hTiny hOffset hCentral hd HS hInt hIm
    (by simpa only [hLA,hUA,hRadius] using hOff) ell j hOrder hDisp hRail hAng hCont

end
end Nuttall.DeficitII
