import Nuttall.DeficitIIFirstModeSameChartsSquareCaps
import Nuttall.DeficitIIFirstModePhysicalSquareFrame
import Nuttall.DeficitID10ActualNativeHeightFibreGeometry
import Nuttall.DeficitID10ActualNativeGeometryContour

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot LensHorizontalOverlap
open Complex Set Filter MeasureTheory Metric
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow PhysicalCutClearance
open LensPhysicalOrientation RightStripBoundary LensEndpointActualLift
open scoped ComplexConjugate
open scoped Topology Interval
noncomputable section

set_option maxHeartbeats 5600000 in
/-- Produce both cap limits and trimmed integrability on the selected
physical frame. Finite-turn and graph data come from its native geometry. -/
theorem firstMode_actual_square_frame_cap_data
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : RightStripBoundary.PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    {q p : ℕ} {u h R lam d Xr L η B K : ℝ} {χ₂ : ℝ → ℝ} :
    let stop := J.contour
    let a := par 0
    let b := par 1
    let χ := supportCut par X
    ∀    {Lc F₁ F₂ : Bool → ℂ → ℂ} {dloU dloL dhiU dhiL μ : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate
      (stop.E tip).chart.tip (Lc tip) stop.Q.R stop.Q.S (if tip then dloU else dloL)
      (if tip then dhiU else dhiL) stop.Q.K)
    (C : ∀ tip, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (LensHorizontalOverlap.sideSign tip))
    (hZ : ∀ tip, (stop.E tip).chart.Z = (D tip).Z)
    (hTip : ∀ tip, (stop.E tip).chart.tip.im = LensHorizontalOverlap.sideSign tip*b)
    (hAxis : ∀ tip r, r ∈ Icc 0 stop.Q.S → (D tip).Z (-(r:ℂ)) ∈ curvedCut b χ)
    (c : Fin p → ℂ) (hu : 0 < u) (hh : 0 < h) (hd : 0 < d)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hR : 2/R = 1+ε*(Real.log u+1-(9/4-2*Real.log 2)))
    (hDX : ∀ s ∈ Ioo (-b) b, HasDerivAt χ (deriv χ s) s)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ s ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ s) s)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hρ : ε^8 ∈ Ioc 0 stop.Q.ρmax) (hWidth : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hTiny : stop.Q.V*(2*(stop.Q.C₁*ε^8)) < stop.Q.my*stop.Q.t₀)
    (hOffset : stop.Q.V*(stop.Q.c₁*ε^8)+stop.Q.V*((stop.Q.V*(stop.Q.c₁*ε^8))/stop.Q.my) ≤ stop.Q.η)
    (hCentral :
      ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q <
        -((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im-4*d8AxisFixedWidth stop.Q)
    (hSeam : d8ActualStoppedLensSeam stop.E stop.Q false < d8ActualStoppedLensSeam stop.E stop.Q true)
    {M : ℝ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) univ)
    (hCenters : ∀ t : Bool, (stop.E t).chart.tip = cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (stop.E t).ρ = ε^8)
    (hOut : ∀ t : Bool, (stop.E t).o = if t then I else -I)
    (hPad : stop.Q.V*(stop.Q.c₁*ε^8) ≤ d8AxisFixedWidth stop.Q)
    (hLen : stop.Q.c₁*ε^8 ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hM : max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m)) < M)
    (hTube : MapsTo id (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d))
    (hρb : ε^8 < b) (hρR : ε^8 ≤ stop.Q.R) (hρS : stop.Q.U*ε^8 ≤ stop.Q.S)
    (hq : 0 < q) (hp : 0 < p) (hL : 0 ≤ L)
    (hChartRadius : ∀ tip, (stop.E tip).chart.R = stop.Q.S)
    (hCut : ∀ tip, stop.Q.C₁*(stop.E tip).ρ < stop.Q.S)
    (hSeed : ∀ tip k : Bool, ∃ t : ℝ, t ∈ Ioo (-(stop.E tip).chart.R) (stop.E tip).chart.R ∧
      ((stop.E tip).chart.velocity k t).im ≠ 0)
    (hStop : ∀ tip k, ((stop.E tip).collar k).stop < (stop.E tip).chart.R)
    (hMom : FirstModeLiteralMomentZero q p a b d ε χ c)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    {T : ℝ}
    (hF : ∀ tip, stop.F tip = fun z => Lc tip (z-(stop.E tip).chart.tip))
    (hdhiU : 0 < dhiU) (hdhiL : 0 < dhiL)
    (hCU : 2*dhiU ≤ stop.Q.C₁) (hCL : 2*dhiL ≤ stop.Q.C₁)
    (h2ρR : 2*ε^8 ≤ stop.Q.R) (h2ρS : stop.Q.U*(2*ε^8) ≤ stop.Q.S)
    (hSmall : stop.Q.K*(2*ε^8) ≤ stop.Q.V⁻¹/8)
    (hμ : 0 < μ) (hAxisAngle : μ*‖(D true).Z₁ 0‖≤(-(D true).Z₁ 0).re)
    (hOutSmall : stop.Q.K*(2*ε^8)<μ/stop.Q.V)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), (D false).Z (conj z)=conj ((D true).Z z))
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier stop.E false bank ∪ d8StoppedCollarCarrier stop.E true bank) ∪
        ⋃ i, (stop.N bank i).closedSource) (hDepth : stop.Q.V*stop.Q.S ≤ b)
    (hCross : 0 < χ 0-ε^8) (hLeft : a < χ 0-ε^8)
    (hFrameL : -T < χ 0-ε^8) (hFrameR : χ 0+ε^8 < T)
    (marks : Finset ℝ) (w : ℂ) (j : Fin 2)
    (F : FirstModePhysicalSquareFrame stop D stop.Q.C₁ b χ marks w T),
    let Y := F.Y
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c ell
    let yL := d8ActualStoppedLensSeam stop.E stop.Q false
    let yU := d8ActualStoppedLensSeam stop.E stop.Q true
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q (ε^8) χ
    (∀ y ∈ Icc yL yU, y ∈ Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y| ≤ (max (stop.Q.c₁/stop.Q.m) 1)*ε^8) →
    (∀ y ∈ Icc yL yU, ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧
      g false y < χ y ∧ χ y < g true y) →
    (∀ y ∈ Icc yL yU, ∀ bank : Bool, cartPoint (g bank y) y ∈ Lip bank) →
    (∀ (z : ℂ) (tip bank : Bool), (if tip then yU < z.im else z.im < yL) →
      (stop.E tip).ρ ≤ ‖z-(stop.E tip).chart.tip‖ →
      d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F tip z →
      (stop.F tip z).arg = endpointSignedLipAngle tip bank
        (lensTurnAngleAtSq (ε^8) stop.Q.c₁ stop.Q.C₁) (‖stop.F tip z‖^2) →
      z ∈ Lip bank) →
    (∀ t ∈ Icc yL yU, ContinuousAt χ t) →
    let flux := fun y => graphHorizontal (fun z : ℂ => (H z).ofLp j/(z-w)) y (-T) T
    ((∀ i : Fin (marks.card+1), Tendsto (fun δ : ℝ => flux (Y i.castSucc+δ))
      (𝓝[>] (0:ℝ)) (𝓝 (flux (Y i.castSucc)))) ∧
    (∀ i : Fin (marks.card+1), Tendsto (fun δ : ℝ => flux (Y i.succ-δ))
      (𝓝[>] (0:ℝ)) (𝓝 (flux (Y i.succ))))) ∧
    (∀ᶠ ζ : ℝ in 𝓝[>] (0:ℝ), ∀ i : Fin (marks.card+1),
      ∀ t∈({Y i.castSucc+ζ,Y i.succ-ζ} : Set ℝ),
        IntervalIntegrable (fun x : ℝ => (H (cartPoint x t)).ofLp j/(cartPoint x t-w))
          volume (-T) T) := by
  intro stop a b χ Lc F₁ F₂ dloU dloL dhiU dhiL μ D C hZ hTip hAxis c hu hh hd ha hb₂
    hDegree hR hDX hDC hD₂ hI hρ hWidth hTiny hOffset hCentral hSeam M HS hCenters hRadius
    hOut hPad hLen hM hTube hρb hρR hρS hq hp hL hChartRadius hCut hSeed hStop hMom hχ hEnds
    hEven hRight T hF hdhiU hdhiL hCU hCL h2ρR h2ρS hSmall hμ hAxisAngle hOutSmall hInv Lip
    hLip hDepth hCross hLeft hFrameL hFrameR marks w j F Y ell H yL yU g
    hMid hMidCont hRail hAng hContχ flux
  have hw (i : Fin (marks.card+2)) : Y i ≠ w.im :=
    fun e => F.poleY ⟨i,e⟩
  apply firstMode_fixed_square_cap_data_of_same_signed_charts stop stop.N stop.R
    D C hZ hTip hAxis c hu hh hd ha hb₂ hDegree hR hDX hDC hD₂ hI hρ hWidth hTiny hOffset hCentral
    hSeam HS hCenters hRadius hOut hPad hLen hM hTube hρb hρR hρS hq hp hL hChartRadius hCut
    hSeed hStop hMom hχ hEnds hEven hRight F.pos.le hF hdhiU hdhiL hCU hCL h2ρR h2ρS hSmall hμ
    hAxisAngle hOutSmall hInv Lip hLip hDepth hCross hLeft hFrameL hFrameR Y w hw j
    hMid hMidCont ?_ ?_ J.middle_parent_height_graph hRail hAng hContχ
  · intro t bank tip i
    exact J.turn_native_finite_height_pullbacks hρ.1 hWidth hdlo hdhi (Set.finite_singleton t) bank tip i
  · exact J.parallel_parent_height_graph hρ.1 hWidth

end
end Nuttall.DeficitII
