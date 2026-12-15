import Nuttall.DeficitIIFirstModeSignedNonrealCapsFromMoments
import Nuttall.DeficitIIFirstModeSignedNativeHeight
import Nuttall.DeficitIIFirstModeNonrealNontipAmbient

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot LensHorizontalOverlap
open Complex Set Filter MeasureTheory Metric
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow PhysicalCutClearance
open scoped Topology
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Nonreal horizontal Cauchy limits for the same signed stopped
contour, deriving tip, non-tip, and exact native height bounds from
literal moments and atlas data. -/
theorem firstMode_nonreal_flux_of_physical_signed_atlas
    (stop : D10ActualStoppedContour)
    (MM : Bool → D8StoppedLipParent → CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K : ℝ}
    {χ χ₂ : ℝ → ℝ}
    {Lc F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate
      (stop.E tip).chart.tip (Lc tip) stop.Q.R stop.Q.S (dlo tip) (dhi tip) stop.Q.K)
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
    {l r y : ℝ} (hlr : l ≤ r) (hy : y ≠ 0) {pole : ℂ} (hPole : y ≠ pole.im)
    (j : Fin 2) {M : ℝ}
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
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y) :
    let PP := d8StoppedArcParents stop.E MM RR
    let A := CauchyPhysicalNativeCells.physicalSource PP
    let Hit := fun (t : ℝ) (j : D8StoppedArcIndex stop.E MM RR) =>
      ((A j).support ∩ (fun s => ((A j).point s).im) ⁻¹' ({t} : Set ℝ)).Finite
    let ParentGraph := fun j : D8StoppedContourIndex D8StoppedLipParent =>
      ∃ x : ℝ → ℝ, ∀ z ∈ (d8StoppedContourSource stop.E MM j).closedSource, z.re=x z.im
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) stop.Q.C₁ (stop.E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) stop.Q.C₁ (stop.E true).ρ)
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c ell
    let yL := d8ActualStoppedLensSeam stop.E stop.Q false
    let yU := d8ActualStoppedLensSeam stop.E stop.Q true
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q (ε^8) χ
    (∀ y ∈ Icc yL yU, y ∈ Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y| ≤ (max (stop.Q.c₁/stop.Q.m) 1)*ε^8) →
    (∀ y ∈ Icc yL yU, ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧
      g false y < χ y ∧ χ y < g true y) →
    (∀ t bank tip i, Hit t ⟨Sum.inr (bank,(Sum.inl (tip,false):D8StoppedLipParent)),i⟩) →
    (∀ bank tip, ParentGraph (Sum.inr (bank,(Sum.inl (tip,true):D8StoppedLipParent)))) →
    (∀ bank k, ParentGraph (Sum.inr (bank,(Sum.inr k:D8StoppedLipParent)))) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    let flux := fun t : ℝ => ∫ x in l..r, (H (cartPoint x t)).ofLp j/(cartPoint x t-pole)
    Tendsto flux (𝓝 y) (𝓝 (flux y)) ∧
    (∀ sL sR : ℕ→ℝ, Tendsto sL atTop (𝓝 y) → Tendsto sR atTop (𝓝 y) →
      Tendsto (fun k => flux (sL k)-flux (sR k)) atTop (𝓝 0)) ∧
    (∀ᶠ t in 𝓝 y, IntervalIntegrable (fun x : ℝ =>
      (H (cartPoint x t)).ofLp j/(cartPoint x t-pole)) volume l r) := by
  intro PP A Hit ParentGraph Bad ell H yL yU g hMid hMidCont hTurn hParallel hMiddle hAnal flux
  have hBox : 0 < stop.Q.R :=
    (mul_pos stop.Q.V_pos (stop.Q.t₀_pos.trans stop.Q.t₀_lt_t₁)).trans stop.Q.physical_clearance
  have hM₁ : 1 < M := (le_max_left _ _).trans_lt hM
  have hMS : 0 < M*ε^8 := mul_pos (zero_lt_one.trans hM₁) hρ.1
  apply firstMode_nonreal_caps_of_signed_geometry_and_moments stop MM RR hq hp c hd ell
    hρ.1 hρb.le hRadius hBox hMS hL hOut hCenters D C hZ hChartRadius hCut hSeed hlr hy hPole j
  · intro t k
    exact firstMode_stopped_native_finite_height_of_signed_anchors stop.E MM RR hOut hSeed hStop
      (finite_singleton t) (hTurn t) hParallel hMiddle k
  · exact hAnal
  · exact hu
  · exact hEven
  · exact HS
  · exact hMom
  · intro z hz hNT
    obtain ⟨B₀,_,hB₀⟩ := firstMode_stopped_H_nonreal_nontip_ambient stop D C hZ hTip hAxis c hu hh hd
      ha hb₂ hDegree hR hDX hDC hD₂ hI hρ hWidth hTiny hOffset hCentral hSeam
      hz j HS hCenters hRadius hOut hPad hLen hM hTube hNT hρb hρR hρS hq hχ hEnds hEven hRight
      hMid hMidCont
    exact ⟨B₀,hB₀⟩

end
end Nuttall.DeficitII
